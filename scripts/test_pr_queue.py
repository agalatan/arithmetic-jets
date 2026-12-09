#!/usr/bin/env python3
"""Offline GraphQL fixtures for the pull request queue."""

import io
import json
import os
import unittest
from contextlib import redirect_stdout
from unittest.mock import mock_open, patch

import pr_queue

from pr_queue import snapshot


REPO = "agalatan/arithmetic-jets"
BRANCH = "codex-baf6/private-topic"
FEEDBACK = "Private feedback from a reviewer."
SHA = "a" * 40


def page(nodes, end=None):
    return {"nodes": nodes, "pageInfo": {"hasNextPage": end is not None, "endCursor": end}}


def pull(number, **fields):
    commit = {"oid": fields.get("headRefOid", SHA), "statusCheckRollup": {"state": "PENDING"},
              "status": {"context": {"state": "SUCCESS"}}}
    return {
        "number": number, "headRefName": BRANCH, "headRepository": {"nameWithOwner": REPO},
        "headRefOid": SHA, "baseRefName": "main", "mergeable": "MERGEABLE",
        "reviewDecision": "CHANGES_REQUESTED", "comments": {"totalCount": 5},
        "reviews": {"totalCount": 3, "nodes": [{"body": FEEDBACK}]},
        "reviewThreads": page([]), "commits": {"nodes": [{"commit": commit}]},
        **fields,
    }


class QueueTests(unittest.TestCase):
    def one_page(self, *pulls):
        def query(doc, **variables):
            self.assertIn("pullRequests(", doc)
            self.assertIsNone(variables["cursor"])
            return {"pullRequests": page(list(pulls))}
        return snapshot(query)

    def test_listing_and_thread_pagination(self):
        active = {"isResolved": False, "isOutdated": False}
        stale = {"isResolved": False, "isOutdated": True}
        resolved = {"isResolved": True, "isOutdated": True}
        first = pull(79, reviewThreads=page([active, resolved], "threads"))
        second = pull(80, headRefOid="b" * 40, baseRefName="codex-baf6/private-base")
        pages = {None: page([first], "pulls"), "pulls": page([second])}
        threads = {"threads": page([stale, active], "more"), "more": page([resolved, stale])}

        def query(doc, **variables):
            if "pullRequests(" in doc:
                return {"pullRequests": pages.pop(variables["cursor"])}
            self.assertIn("pullRequest(", doc)
            self.assertEqual(variables["number"], 79)
            return {"pullRequest": {"headRefOid": SHA,
                                    "reviewThreads": threads.pop(variables["cursor"])}}

        rows = snapshot(query)
        self.assertFalse(pages or threads)
        self.assertCountEqual([row["pr"] for row in rows], [79, 80])
        by_pr = {row["pr"]: row for row in rows}
        self.assertEqual(by_pr[79], {
            "pr": 79, "sha": SHA, "mergeable": "MERGEABLE", "review": "CHANGES_REQUESTED",
            "unresolved": 4, "outdated": 2, "ci": "PENDING", "independent": "SUCCESS",
            "comments": 5, "reviews": 3, "stacked": False,
        })
        self.assertTrue(by_pr[80]["stacked"])
        self.assertEqual(by_pr[80]["unresolved"], 0)
        self.assertEqual(by_pr[80]["sha"], "b" * 40)
        for private in (BRANCH, second["baseRefName"], FEEDBACK):
            self.assertNotIn(private, json.dumps(rows))

    def test_forks_deleted_repositories_and_lookalikes(self):
        ignored = [
            pull(1, headRepository={"nameWithOwner": "someone/arithmetic-jets"}),
            pull(2, headRepository=None),
            pull(3, headRefName="codex-baf60/lookalike"),
            pull(4, headRefName="codex-91c5/another-owner"),
            pull(5, headRefName="feature/" + BRANCH),
        ]
        for pr in ignored:
            pr["reviewThreads"] = page([], "must-not-fetch")
        self.assertEqual(self.one_page(*ignored), [])

    def test_missing_status_and_decision(self):
        for status in (None, {"context": None}):
            with self.subTest(status=status):
                commit = {"oid": SHA, "statusCheckRollup": None, "status": status}
                pr = pull(81, baseRefName="master", reviewDecision=None, mergeable="UNKNOWN",
                          commits={"nodes": [{"commit": commit}]})
                row, = self.one_page(pr)
                self.assertEqual(row["mergeable"], "UNKNOWN")
                self.assertFalse(row["stacked"])
                for key in ("ci", "independent", "review"):
                    self.assertEqual(row[key], "NONE")

    def test_inconsistent_heads_abort_snapshot(self):
        stale = pull(82)
        stale["commits"]["nodes"][0]["commit"]["oid"] = "b" * 40
        with self.assertRaisesRegex(RuntimeError, "Latest commit"):
            self.one_page(stale)

        def query(doc, **variables):
            if "pullRequests(" in doc:
                return {"pullRequests": page([pull(82, reviewThreads=page([], "more"))])}
            return {"pullRequest": {"headRefOid": "b" * 40, "reviewThreads": page([])}}

        with self.assertRaisesRegex(RuntimeError, "head changed"):
            snapshot(query)

    def test_missing_and_repeated_cursors(self):
        for cursor in (None, "again"):
            connection = page([], cursor)
            connection["pageInfo"]["hasNextPage"] = True
            with self.subTest(cursor=cursor), self.assertRaisesRegex(RuntimeError, "cursor"):
                snapshot(lambda doc, **variables: {"pullRequests": connection})

    @patch("pr_queue.subprocess.run")
    def test_query_arguments_and_failures(self, run):
        cursor = "opaque/&=value"
        run.return_value.returncode = 0
        run.return_value.stdout = json.dumps({"data": {"repository": {"pullRequest": None}}})
        result = pr_queue.api(pr_queue.THREADS, number=79, cursor=cursor)
        self.assertEqual(result, {"pullRequest": None})
        args, = run.call_args.args
        self.assertEqual(args[:5], ["gh", "api", "--hostname", "github.com", "graphql"])
        self.assertIn("query=" + pr_queue.THREADS, args)
        self.assertIn("number=79", args)
        self.assertIn("cursor=" + cursor, args)
        self.assertNotIn(cursor, pr_queue.THREADS)
        self.assertNotIn("shell", run.call_args.kwargs)

        run.return_value.stdout = json.dumps({"data": {}, "errors": [{"message": FEEDBACK}]})
        for code in (0, 1):
            with self.subTest(code=code), self.assertRaises(RuntimeError) as error:
                run.return_value.returncode = code
                pr_queue.api(pr_queue.PULLS, cursor=None)
            self.assertNotIn(FEEDBACK, str(error.exception))

    def test_unknown_text_cannot_enter_the_summary(self):
        with self.assertRaisesRegex(RuntimeError, "Unexpected GitHub status"):
            self.one_page(pull(84, reviewDecision=FEEDBACK))

    def test_rendered_output(self):
        response = {"pullRequests": page([pull(83, baseRefName="private-base")])}
        summary = mock_open()
        output = io.StringIO()
        with patch.object(pr_queue, "api", return_value=response), redirect_stdout(output), \
                patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": "summary"}), \
                patch("builtins.open", summary):
            pr_queue.main()
        line, = output.getvalue().splitlines()
        self.assertTrue(line.startswith("PR_QUEUE "))
        self.assertEqual(json.loads(line.split(" ", 1)[1])["pr"], 83)
        report = "".join(call.args[0] for call in summary().write.call_args_list)
        self.assertIn("83", report)
        self.assertIn("CHANGES_REQUESTED", report)
        for private in (BRANCH, "private-base", FEEDBACK):
            self.assertNotIn(private, output.getvalue() + report)


if __name__ == "__main__":
    unittest.main()
