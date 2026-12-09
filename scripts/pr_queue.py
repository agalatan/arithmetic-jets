#!/usr/bin/env python3
"""Read the current codex-baf6 pull request queue without fetching feedback text."""

import json
import os
import re
import subprocess


REPO = "agalatan/arithmetic-jets"
PREFIX = "codex-baf6/"
PULLS = """
query($cursor: String) {
  repository(owner: "agalatan", name: "arithmetic-jets") {
    pullRequests(states: [OPEN], first: 50, after: $cursor,
                 orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number headRefName headRepository { nameWithOwner } headRefOid baseRefName
        mergeable reviewDecision comments { totalCount } reviews { totalCount }
        reviewThreads(first: 100) {
          pageInfo { hasNextPage endCursor }
          nodes { isResolved isOutdated }
        }
        commits(last: 1) {
          nodes { commit {
            oid statusCheckRollup { state }
            status { context(name: "Independent review") { state } }
          } }
        }
      }
    }
  }
}
"""
THREADS = """
query($number: Int!, $cursor: String!) {
  repository(owner: "agalatan", name: "arithmetic-jets") {
    pullRequest(number: $number) {
      headRefOid
      reviewThreads(first: 100, after: $cursor) {
        pageInfo { hasNextPage endCursor }
        nodes { isResolved isOutdated }
      }
    }
  }
}
"""


def api(doc, **variables):
    args = ["gh", "api", "--hostname", "github.com", "graphql", "-f", "query=" + doc]
    for key, value in variables.items():
        if value is not None:
            args.extend(["-F" if isinstance(value, int) else "-f", f"{key}={value}"])
    result = subprocess.run(args, capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError("GitHub GraphQL request failed")
    payload = json.loads(result.stdout)
    if payload.get("errors"):
        raise RuntimeError("GitHub returned an incomplete GraphQL response")
    return payload["data"]["repository"]


def nodes(connection, more):
    """Walk a connection, rejecting incomplete or repeated pagination cursors."""
    seen = set()
    while True:
        yield from connection["nodes"]
        info = connection["pageInfo"]
        if not info["hasNextPage"]:
            return
        cursor = info["endCursor"]
        if not cursor or cursor in seen:
            raise RuntimeError("Invalid GraphQL pagination cursor")
        seen.add(cursor)
        connection = more(cursor)


def state(value, allowed):
    if value is None:
        return "NONE"
    if value not in allowed:
        raise RuntimeError("Unexpected GitHub status")
    return value


def record(pr, query):
    number, sha = int(pr["number"]), pr["headRefOid"]
    if not re.fullmatch(r"[a-f0-9]{40}", sha):
        raise RuntimeError("Invalid head commit")
    commits = pr["commits"]["nodes"]
    if not commits or commits[-1]["commit"]["oid"] != sha:
        raise RuntimeError("Latest commit does not match the pull request head")
    commit = commits[-1]["commit"]

    def more(cursor):
        current = query(THREADS, number=number, cursor=cursor)["pullRequest"]
        if not current or current["headRefOid"] != sha:
            raise RuntimeError("Pull request head changed while reading review threads")
        return current["reviewThreads"]

    unresolved = outdated = 0
    for thread in nodes(pr["reviewThreads"], more):
        if not thread["isResolved"]:
            unresolved += 1
            outdated += int(thread["isOutdated"])

    checks = {"SUCCESS", "FAILURE", "PENDING", "EXPECTED", "ERROR"}
    decisions = {"APPROVED", "CHANGES_REQUESTED", "REVIEW_REQUIRED"}
    independent = (commit.get("status") or {}).get("context") or {}
    return {
        "pr": number, "sha": sha,
        "mergeable": state(pr["mergeable"], {"MERGEABLE", "CONFLICTING", "UNKNOWN"}),
        "review": state(pr["reviewDecision"], decisions),
        "ci": state((commit.get("statusCheckRollup") or {}).get("state"), checks),
        "independent": state(independent.get("state"), checks),
        "unresolved": unresolved, "outdated": outdated,
        "comments": int(pr["comments"]["totalCount"]), "reviews": int(pr["reviews"]["totalCount"]),
        "stacked": pr["baseRefName"] not in {"main", "master"},
    }


def snapshot(query):
    def listing(cursor):
        return query(PULLS, cursor=cursor)["pullRequests"]

    return [record(pr, query) for pr in nodes(listing(None), listing)
            if pr and (pr.get("headRepository") or {}).get("nameWithOwner") == REPO
            and (pr.get("headRefName") or "").startswith(PREFIX)]


def main():
    rows = snapshot(api)
    for row in rows:
        print("PR_QUEUE " + json.dumps(row, sort_keys=True, separators=(",", ":")))
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a", encoding="utf-8") as out:
            print("### Open pull requests", file=out)
            print("\nPR | Mergeable | Review | CI | Independent | Unresolved | Outdated | "
                  "Comments | Reviews | Stacked", file=out)
            print(" | ".join(["---"] * 10), file=out)
            for row in rows:
                print("{pr} | {mergeable} | {review} | {ci} | {independent} | {unresolved} | "
                      "{outdated} | {comments} | {reviews} | {stacked}".format(**row), file=out)


if __name__ == "__main__":
    main()
