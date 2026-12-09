#!/usr/bin/env python3
"""Offline tests for scripts/land_queue.py using a stateful mock `gh`.

Covers queue order, the single-landing lock, release and requeue, the refusals that drop a PR
from the queue, and recovery from a landing run that never released the lock.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
QUEUE = ROOT / "scripts" / "land_queue.py"

MOCK_GH = r'''#!/usr/bin/env python3
import json, os, re, subprocess, sys
from pathlib import Path

path = Path(os.environ["MOCK_GH_STATE"])
data = json.loads(path.read_text())
args = sys.argv[1:]


def save():
    path.write_text(json.dumps(data, indent=1))


def opt(name, default=None):
    return args[args.index(name) + 1] if name in args else default


def jq(expr, obj):
    return subprocess.run(["jq", "-r", expr], input=json.dumps(obj), text=True,
                          capture_output=True, check=True).stdout


def tick():
    data["clock"] += 1
    return "2026-01-01T00:%02d:%02dZ" % divmod(data["clock"], 60)


if args[:2] == ["repo", "view"]:
    sys.stdout.write(jq(opt("--jq"), {"defaultBranchRef": {"name": "main"}}))
elif args[:2] == ["pr", "list"]:
    out = [dict(p, labels=[{"name": n} for n in p["labels"]])
           for p in data["prs"].values() if p["state"] == "OPEN"]
    for p in out:
        p.pop("state")
    sys.stdout.write(json.dumps(out))
elif args[:2] == ["pr", "edit"]:
    pr = data["prs"][args[2]]
    add, rem = opt("--add-label"), opt("--remove-label")
    if add:
        if add not in data["repo_labels"]:
            sys.exit(1)
        if add not in pr["labels"]:
            pr["labels"].append(add)
            data["events"].setdefault(args[2], []).append(
                {"event": "labeled", "label": {"name": add}, "created_at": tick()})
    if rem:
        pr["labels"] = [n for n in pr["labels"] if n != rem]
    save()
elif args[:2] == ["pr", "comment"]:
    data["comments"].append([int(args[2]), opt("--body")])
    save()
elif args[:2] == ["label", "create"]:
    if args[2] not in data["repo_labels"]:
        data["repo_labels"].append(args[2])
    save()
elif args[:2] == ["label", "delete"]:
    data["repo_labels"] = [n for n in data["repo_labels"] if n != args[2]]
    for pr in data["prs"].values():
        pr["labels"] = [n for n in pr["labels"] if n != args[2]]
    save()
elif args[:2] == ["run", "list"]:
    sys.stdout.write(json.dumps(data["runs"].get(opt("--branch"), [])))
elif args[:2] == ["workflow", "run"]:
    data["dispatched"].append(args[2:])
    if args[2] == "lean.yml":
        data["runs"].setdefault(opt("--ref"), []).insert(0, {"status": "in_progress"})
    save()
elif args[0] == "api":
    endpoint = next(a for a in args[1:] if a.startswith("repos/"))
    m = re.search(r"/issues/(\d+)/events", endpoint)
    if m:
        obj = data["events"].get(m.group(1), [])
    else:
        sha = re.search(r"/commits/([0-9a-f]+)/statuses", endpoint).group(1)
        obj = data["statuses"].get(sha, [])
    sys.stdout.write(jq(opt("--jq"), obj))
else:
    raise SystemExit("unhandled mock gh call: %r" % (args,))
'''


def sha(ch: str) -> str:
    return ch * 40


class Harness:
    def __init__(self, tmp: Path) -> None:
        self.state = tmp / "state.json"
        bindir = tmp / "bin"
        bindir.mkdir()
        mock = bindir / "gh"
        mock.write_text(MOCK_GH, encoding="utf-8")
        mock.chmod(mock.stat().st_mode | stat.S_IEXEC)
        self.env = dict(os.environ, PATH=f"{bindir}{os.pathsep}{os.environ['PATH']}",
                        MOCK_GH_STATE=str(self.state), GITHUB_REPOSITORY="o/r",
                        LAND_LOCK_GRACE_SECONDS="180")
        self.write({"clock": 0, "prs": {}, "events": {}, "statuses": {}, "runs": {},
                    "repo_labels": ["RFC", "WIP"], "comments": [], "dispatched": []})

    def read(self) -> dict:
        return json.loads(self.state.read_text())

    def write(self, data: dict) -> None:
        self.state.write_text(json.dumps(data))

    def add_pr(self, number: int, branch: str, head: str, reviewer: str | None,
               **extra: object) -> None:
        data = self.read()
        data["prs"][str(number)] = dict(
            {"number": number, "state": "OPEN", "headRefName": branch, "headRefOid": head,
             "baseRefName": "main", "isDraft": False, "isCrossRepository": False,
             "labels": []}, **extra)
        if reviewer:
            data["statuses"][head] = [{"context": "Independent review", "state": "success",
                                       "description": f"[{reviewer}] approve: checked"}]
        self.write(data)

    def edit(self, fn) -> None:
        data = self.read()
        fn(data)
        self.write(data)

    def run(self, *argv: str, now: str | None = None, ok: bool = True) -> str:
        env = dict(self.env)
        if now:
            env["LAND_QUEUE_NOW"] = now
        res = subprocess.run([sys.executable, str(QUEUE), *argv], env=env, text=True,
                             capture_output=True)
        assert (res.returncode == 0) == ok, (argv, res.stdout, res.stderr)
        return res.stdout

    def lean_dispatches(self) -> list[str]:
        return [next(a for a in d if a.startswith("pr=")) for d in self.read()["dispatched"]
                if d[0] == "lean.yml"]

    def labels(self, number: int) -> list[str]:
        return self.read()["prs"][str(number)]["labels"]

    def finish_run(self, branch: str, conclusion: str = "failure") -> None:
        self.edit(lambda d: [r.update(status="completed", conclusion=conclusion)
                             for r in d["runs"].get(branch, []) if r["status"] != "completed"])


def test_fifo_lock_release_and_requeue(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(11, "codex-aaaa/one", sha("a"), "gemini-cc8d")
    h.add_pr(12, "gemini-cc8d/two", sha("b"), "codex-7f3a")
    h.add_pr(13, "codex-bbbb/three", sha("c"), "claude-64ee")
    # Queue order is the order of the /land requests, not the PR number.
    h.run("enqueue", "12", sha("b"))
    h.run("enqueue", "11", sha("a"))
    assert "started landing PR #12" in h.run("next")
    assert h.labels(12) == ["LAND:" + sha("b"), "LANDING"]
    # While that check runs, nothing else starts, however often the dispatcher fires.
    assert "busy" in h.run("next")
    h.run("enqueue", "13", sha("c"))
    assert "busy" in h.run("next")
    assert h.lean_dispatches() == ["pr=12"]

    # Trunk moved under PR 12: it keeps its label and is started again before 11 and 13.
    h.finish_run("gemini-cc8d/two")
    h.run("release", "12", sha("b"), "requeue")
    assert h.labels(12) == ["LAND:" + sha("b")]
    assert h.read()["dispatched"][-1][0] == "land.yml"
    assert "started landing PR #12" in h.run("next")

    # It lands. The queue moves on in request order.
    h.finish_run("gemini-cc8d/two")
    h.run("release", "12", sha("b"), "landed")
    h.edit(lambda d: d["prs"]["12"].update(state="MERGED"))
    assert "LAND:" + sha("b") not in h.read()["repo_labels"]
    assert "started landing PR #11" in h.run("next")
    h.finish_run("codex-aaaa/one")
    h.run("release", "11", sha("a"), "failed")
    assert h.labels(11) == []
    assert any(n == 11 and "did not pass" in body for n, body in h.read()["comments"])
    assert "started landing PR #13" in h.run("next")
    h.finish_run("codex-bbbb/three")
    h.run("release", "13", sha("c"), "landed")
    h.edit(lambda d: d["prs"]["13"].update(state="MERGED"))
    assert "idle" in h.run("next")
    assert h.lean_dispatches() == ["pr=12", "pr=12", "pr=11", "pr=13"]


def test_refusals_drop_from_queue(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(21, "codex-aaaa/moved", sha("1"), "gemini-cc8d")
    h.add_pr(22, "codex-aaaa/self", sha("2"), "codex-7f3a")          # same family
    h.add_pr(23, "codex-aaaa/unreviewed", sha("3"), None)
    h.add_pr(24, "codex-aaaa/held", sha("4"), "gemini-cc8d")
    h.add_pr(25, "codex-aaaa/stacked", sha("5"), "gemini-cc8d", baseRefName="codex-aaaa/held")
    h.add_pr(26, "codex-aaaa/blocked", sha("6"), "gemini-cc8d")
    h.add_pr(27, "codex-aaaa/good", sha("7"), "claude-64ee", mergeable="MERGEABLE")
    h.add_pr(28, "codex-aaaa/conflict", sha("8"), "gemini-cc8d")
    for n, c in ((21, "1"), (22, "2"), (23, "3"), (24, "4"), (25, "5"), (26, "6"), (28, "8"),
                 (27, "7")):
        h.run("enqueue", str(n), sha(c))

    def spoil(d: dict) -> None:
        d["prs"]["21"]["headRefOid"] = sha("9")                     # pushed after /land
        d["prs"]["24"]["labels"].append("HOLD:gemini-cc8d")
        d["prs"]["28"]["mergeable"] = "CONFLICTING"           # trunk moved after /land
        d["statuses"][sha("6")].insert(0, {"context": "Independent review", "state": "failure",
                                           "description": "[claude-64ee] block: wrong"})
    h.edit(spoil)

    assert "started landing PR #27" in h.run("next")
    assert h.lean_dispatches() == ["pr=27"]
    dropped = {n: body for n, body in h.read()["comments"] if "Removed from the landing" in body}
    assert sorted(dropped) == [21, 22, 23, 24, 25, 26, 28], sorted(dropped)
    assert "conflicts with" in dropped[28]
    assert "head moved" in dropped[21]
    assert "Independent review" in dropped[22] and "Independent review" in dropped[23]
    assert "HOLD:gemini-cc8d" in dropped[24]
    assert "not trunk" in dropped[25]
    for n in (21, 22, 23, 25, 26, 28):
        assert h.labels(n) == [], (n, h.labels(n))
    assert h.labels(24) == ["HOLD:gemini-cc8d"]


def test_enqueue_supersedes_and_validates(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(31, "codex-aaaa/x", sha("a"), "gemini-cc8d")
    h.run("enqueue", "31", sha("a"))
    h.run("enqueue", "31", sha("a"))                                 # repeated /land
    assert h.labels(31) == ["LAND:" + sha("a")]
    assert any("already queued" in body for _, body in h.read()["comments"])
    h.run("enqueue", "31", sha("b"))                                 # /land on a new commit
    assert h.labels(31) == ["LAND:" + sha("b")]
    assert "LAND:" + sha("a") not in h.read()["repo_labels"]
    h.run("enqueue", "31", "not-a-sha", ok=False)
    h.run("enqueue", "99", sha("a"), ok=False)                       # not an open PR
    h.run("release", "31", sha("b"), "bogus", ok=False)
    h.run("frobnicate", ok=False)


def test_stale_lock_is_reaped(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(41, "codex-aaaa/crashed", sha("a"), "gemini-cc8d")
    h.add_pr(42, "codex-aaaa/waiting", sha("b"), "gemini-cc8d")
    h.run("enqueue", "41", sha("a"))
    h.run("enqueue", "42", sha("b"))
    assert "started landing PR #41" in h.run("next")
    # The run was cancelled before its release job could run.
    h.finish_run("codex-aaaa/crashed")
    # Just after dispatch the run may not be listed yet, so a fresh lock still counts as busy.
    assert "busy" in h.run("next", now="2026-01-01T00:01:00Z")
    out = h.run("next", now="2026-01-01T00:10:00Z")
    assert "reaped stale landing lock on PR #41" in out and "started landing PR #42" in out
    assert h.labels(41) == []
    assert h.labels(42) == ["LAND:" + sha("b"), "LANDING"]
    assert any(n == 41 and "ended without landing" in body for n, body in h.read()["comments"])


def test_stale_lock_after_green_check_keeps_place(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(51, "codex-aaaa/old-branch", sha("a"), "gemini-cc8d")
    h.add_pr(52, "codex-aaaa/waiting", sha("b"), "gemini-cc8d")
    h.run("enqueue", "51", sha("a"))
    h.run("enqueue", "52", sha("b"))
    assert "started landing PR #51" in h.run("next")
    # A branch without the release job: its check passed, trunk had moved, nothing reported.
    h.finish_run("codex-aaaa/old-branch", "success")
    out = h.run("next", now="2026-01-01T00:10:00Z")
    assert "kept in the queue" in out and "started landing PR #51" in out, out
    assert h.labels(51) == ["LAND:" + sha("a"), "LANDING"]
    assert h.lean_dispatches() == ["pr=51", "pr=51"]
    # If it has since become unlandable, the usual checks drop it and the queue moves on.
    h.finish_run("codex-aaaa/old-branch", "success")
    h.edit(lambda d: d["prs"]["51"]["labels"].append("WIP"))
    out = h.run("next", now="2026-01-01T00:20:00Z")
    assert "dropped PR #51" in out and "started landing PR #52" in out, out


def main() -> int:
    tests = (test_fifo_lock_release_and_requeue, test_refusals_drop_from_queue,
             test_enqueue_supersedes_and_validates, test_stale_lock_is_reaped,
             test_stale_lock_after_green_check_keeps_place)
    for test in tests:
        with tempfile.TemporaryDirectory(prefix="aj_land_queue_") as tmp:
            test(Path(tmp))
    print(f"OK: all {len(tests)} landing-queue tests passed (order, lock, requeue, refusals, "
          "stale-lock recovery).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
