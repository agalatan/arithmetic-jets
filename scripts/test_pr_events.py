#!/usr/bin/env python3
"""Offline checks for the PR event router."""

import json
import os
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from pr_events import PREFIXES, main, route


REPO = {"full_name": "agalatan/arithmetic-jets"}
BRANCH = "codex-baf6/difference-height"
SHA, OLD = "a" * 40, "b" * 40
SENDER = {"login": "agalatan"}
BODY = "Private review text must never reach the event record."


class EventTests(unittest.TestCase):
    def setUp(self):
        self.pr = {
            "number": 79, "state": "open", "draft": False,
            "head": {"repo": REPO, "ref": BRANCH, "sha": SHA},
            "base": {"repo": REPO, "ref": "main"},
        }

    def get(self, path):
        endpoint = path.partition("?")[0]
        if endpoint == "pulls/79":
            return self.pr
        if endpoint in {f"commits/{sha}/pulls" for sha in (SHA, OLD)}:
            # Even a superseded commit can still be associated with the PR.
            return [self.pr]
        self.fail(f"Unexpected REST lookup: {path}")

    def check_event(self, event, *, accept=True, **fields):
        payload = {"repository": REPO, "sender": SENDER, **fields}
        result = route(event, payload, self.get)
        if not accept:
            self.assertIsNone(result)
            return
        self.assertIsInstance(result, dict)
        self.assertEqual((result["pr"], result["sha"], result["event"]), (79, SHA, event))
        self.assertIsInstance(result["action"], str)
        self.assertNotIn(BODY, json.dumps(result))
        return result

    def test_queue_only_runs_on_an_accepted_owner_event(self):
        for ref, body, expected in [(BRANCH, BODY, "scan_queue=true\n"),
                                    ("codex-91c5/topic", BODY, ""),
                                    (BRANCH, "[codex-baf6] own comment", "")]:
            with self.subTest(ref=ref, body=body), TemporaryDirectory() as tmp:
                self.pr["head"]["ref"] = ref
                payload = {"repository": REPO, "action": "created", "sender": SENDER,
                           "issue": {"number": 79, "pull_request": {}},
                           "comment": {"id": 29, "body": body}}
                event, output = Path(tmp, "event"), Path(tmp, "output")
                event.write_text(json.dumps(payload))
                output.touch()
                env = {"GITHUB_EVENT_PATH": str(event), "GITHUB_EVENT_NAME": "issue_comment",
                       "GITHUB_RUN_ID": "789", "GITHUB_OUTPUT": str(output),
                       "GITHUB_STEP_SUMMARY": str(Path(tmp, "summary"))}
                with patch.dict(os.environ, env), patch("pr_events.api", self.get), \
                        redirect_stdout(StringIO()):
                    main()
                self.assertEqual(output.read_text(), expected)

    def test_pull_request_lifecycle(self):
        for action in ("opened", "synchronize", "closed"):
            with self.subTest(action=action):
                self.pr["state"] = "closed" if action == "closed" else "open"
                self.check_event("pull_request", action=action, number=79, pull_request=self.pr)

    def test_inline_comment_and_review(self):
        comment = {"id": 123, "user": SENDER, "body": BODY, "commit_id": SHA}
        self.check_event("pull_request_review_comment", action="created",
                         pull_request=self.pr, comment=comment)
        self.check_event("pull_request_review", action="submitted", pull_request=self.pr,
                         review={**comment, "state": "changes_requested"})

    def test_conversation_comments(self):
        issue = {"number": 79, "pull_request": {"url": "https://api.github.com/repos/"
                                               "agalatan/arithmetic-jets/pulls/79"}}
        comment = {"id": 124, "user": SENDER, "body": "[gemini-cc8d] " + BODY}
        self.check_event("issue_comment", action="created", issue=issue, comment=comment)
        self.check_event("issue_comment", accept=False, action="created", issue=issue,
                         comment={**comment, "body": "[codex-baf6] " + BODY})
        self.check_event("issue_comment", accept=False, action="created",
                         issue={"number": 79}, comment=comment)

    def test_repository_and_branch_scope(self):
        foreign = {"full_name": "someone/arithmetic-jets"}
        self.check_event("pull_request", accept=False, action="opened", number=79,
                         repository=foreign, pull_request=self.pr)
        for repo, branch in ((foreign, BRANCH), (REPO, "codex-91c50/lookalike"),
                             (REPO, "codex-ffff/other"),
                             (REPO, "codex-9b3b0/lookalike"),
                             (REPO, "codex-baf60/lookalike")):
            with self.subTest(repo=repo, ref=branch):
                self.pr["head"].update(repo=repo, ref=branch)
                self.check_event("pull_request", accept=False, action="opened", number=79,
                                 pull_request=self.pr)

    def test_feedback_is_scoped_to_the_owner(self):
        from itertools import permutations
        for owner, peer in permutations((prefix[:-1] for prefix in PREFIXES), 2):
            with self.subTest(owner=owner):
                self.pr["head"]["ref"] = f"{owner}/test"
                issue = {"number": 79, "pull_request": {"url": "stub"}}
                for sender in (owner, peer):
                    reply = {"id": 221, "body": f"  [{sender}] " + BODY}
                    rec = self.check_event("issue_comment", action="created", issue=issue,
                                           comment=reply, accept=sender != owner)
                    if sender != owner:
                        self.assertEqual(rec["owner"], owner)
                        self.assertEqual(rec["repository"], REPO["full_name"])
                    self.check_event("pull_request_review_comment", action="created",
                                     pull_request=self.pr, comment=reply, accept=sender != owner)

    def test_workflow_and_router_agree(self):
        from pathlib import Path
        import re
        workflow = (Path(__file__).resolve().parents[1] /
                    ".github/workflows/pr-events.yml").read_text()
        self.assertEqual(set(PREFIXES), {"codex-baf6/", "codex-91c5/", "codex-58b1/", "codex-9b3b/"})
        self.assertEqual(set(PREFIXES), set(re.findall(r"'([^'\s]+/)\*\*'", workflow)))
        self.assertEqual(set(PREFIXES), set(re.findall(r"head.ref, '([^']+/)'", workflow)))

    def test_all_owners_status_and_push(self):
        for prefix in PREFIXES:
            with self.subTest(prefix=prefix):
                self.pr["head"]["ref"] = branch = prefix + "topic"
                self.check_event("pull_request", action="opened", pull_request=self.pr)
                rec = self.check_event("status", sha=SHA, context="Independent review",
                                       state="success")
                self.assertEqual(rec["owner"], prefix[:-1])
                run = {"id": 42, "name": "Lean 4 & Manuscript Verification",
                       "head_repository": REPO, "head_branch": branch, "head_sha": SHA,
                       "event": "push", "conclusion": "success"}
                self.check_event("workflow_run", action="completed", workflow_run=run)
                self.check_event("workflow_run", action="completed", accept=False,
                                 workflow_run={**run, "head_branch": BRANCH})

    def test_independent_review_status(self):
        for sha in (SHA, OLD):
            with self.subTest(sha=sha):
                self.check_event("status", accept=sha == SHA, sha=sha,
                                 context="Independent review", state="success",
                                 description="Approved by gemini-cc8d")

    def test_labels_and_superseded_head(self):
        for label in ("HOLD:gemini-cc8d", "RFC", "WIP", "unrelated"):
            self.check_event("pull_request", action="labeled", label={"name": label},
                             pull_request=self.pr, accept=label != "unrelated")
        old_pr = {**self.pr, "head": {**self.pr["head"], "sha": OLD}}
        self.check_event("pull_request", action="synchronize", pull_request=old_pr, accept=False)
        self.check_event("pull_request", action="closed", pull_request=self.pr, accept=False)
        self.check_event("status", sha=SHA, state="failure", context="unrelated", accept=False)

    def test_old_review_is_linked_without_echoing_its_text(self):
        # A late comment on an old diff still needs a human response on the current head.
        review = {"id": 29, "commit_id": OLD, "state": "changes_requested", "body": BODY}
        record = self.check_event("pull_request_review", action="submitted",
                                  pull_request=self.pr, review=review)
        self.assertEqual(record["action"], "changes_requested")
        self.assertEqual(record["url"], "https://github.com/agalatan/arithmetic-jets/"
                                        "pull/79#pullrequestreview-29")

    def test_completed_push_workflow(self):
        for sha in (SHA, OLD):
            with self.subTest(sha=sha):
                run = {"id": 2468, "name": "Lean 4 & Manuscript Verification",
                       "head_repository": REPO, "head_branch": BRANCH, "head_sha": sha,
                       "event": "push", "status": "completed", "conclusion": "failure",
                       "pull_requests": []}
                self.check_event("workflow_run", accept=sha == SHA, action="completed",
                                 workflow_run=run)


if __name__ == "__main__":
    unittest.main()
