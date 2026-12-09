"""Route GitHub Actions events to a read-only summary for the proof reviewer."""

import json
import os
from pathlib import Path
import re
import subprocess

REPO = "agalatan/arithmetic-jets"
PREFIXES = ("codex-baf6/", "codex-91c5/", "codex-58b1/", "codex-9b3b/")
LEAN = "Lean 4 & Manuscript Verification"


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"]))


def owned(pr):
    head = pr["head"]
    return ((head.get("repo") or {}).get("full_name") == REPO
            and head["ref"].startswith(PREFIXES))


def route(event_name, payload, get):
    """Use only the routing fields. Never render a comment, title or branch as a command."""
    if payload["repository"]["full_name"] != REPO:
        return None
    action = payload.get("action")
    target = ""
    branch = None
    if event_name in {"workflow_run", "status"}:
        if event_name == "workflow_run":
            run = payload["workflow_run"]
            if (action != "completed" or run["name"] != LEAN or run["event"] != "push"
                    or run["head_repository"]["full_name"] != REPO
                    or not run["head_branch"].startswith(PREFIXES)):
                return None
            sha, action = run["head_sha"], run["conclusion"]
            branch = run["head_branch"]
            target = f"actions/runs/{int(run['id'])}"
        else:
            if payload["context"] != "Independent review":
                return None
            sha, action = payload["sha"], payload["state"]
        if not re.fullmatch(r"[a-f0-9]{40}", sha):
            return None
        # Push workflows often have an empty pull_requests array. Resolve the commit
        # and reject earlier heads even when the commit is still part of the PR.
        pr = next((p for p in get(f"commits/{sha}/pulls")
                   if owned(p) and p["state"] == "open" and p["head"]["sha"] == sha
                   and (branch is None or p["head"]["ref"] == branch)), None)
        if pr is None:
            return None
    else:
        if event_name == "issue_comment":
            issue = payload["issue"]
            if "pull_request" not in issue:
                return None
            number = issue["number"]
        elif event_name in {"pull_request", "pull_request_review", "pull_request_review_comment"}:
            number = payload["pull_request"]["number"]
        else:
            return None
        feedback = payload.get("comment") or payload.get("review") or {}
        pr = get(f"pulls/{int(number)}")
        if not owned(pr) or (pr["state"] == "closed") != (action == "closed"):
            return None
        # Multiple agents share a GitHub login. Suppress only the owner of this PR.
        owner = pr["head"]["ref"].split("/", 1)[0]
        if (feedback.get("body") or "").lstrip().startswith(f"[{owner}]"):
            return None
        if event_name == "pull_request":
            if payload["pull_request"]["head"]["sha"] != pr["head"]["sha"]:
                return None
            if action in {"labeled", "unlabeled"}:
                label = payload["label"]["name"]
                if not (label.startswith("HOLD:") or label in {"RFC", "WIP"}):
                    return None
                action = "blocker_" + action
            if action == "closed" and payload["pull_request"].get("merged"):
                action = "merged"
        if feedback.get("id"):
            anchor = {"issue_comment": "issuecomment-", "pull_request_review": "pullrequestreview-",
                      "pull_request_review_comment": "discussion_r"}[event_name]
            target = f"pull/{int(number)}#{anchor}{int(feedback['id'])}"
        if event_name == "pull_request_review" and action == "submitted":
            action = feedback["state"].lower()

    number = int(pr["number"])
    return {"repository": REPO, "owner": pr["head"]["ref"].split("/", 1)[0],
            "pr": number, "sha": pr["head"]["sha"], "event": event_name,
            "action": action, "url": f"https://github.com/{REPO}/{target or f'pull/{number}'}"}


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    record = route(os.environ["GITHUB_EVENT_NAME"], event, api)
    if record is None:
        print("Skipped an unrelated or superseded event.")
        return
    record["run_id"] = int(os.environ["GITHUB_RUN_ID"])
    print("PR_EVENT " + json.dumps(record, sort_keys=True))
    if record["owner"] == "codex-baf6" and os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            print("scan_queue=true", file=out)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print(f"### [PR #{record['pr']}]({record['url']})", file=out)
        print(f"\n{record['event']} · {record['action']} · `{record['sha']}`", file=out)


if __name__ == "__main__":
    main()
