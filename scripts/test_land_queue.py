#!/usr/bin/env python3
"""Offline tests for scripts/land_queue.py using a stateful mock `gh`.

Covers queue order, how a landing train is filled (`LAND_TRAIN_MAX`, `LAND-SOLO`), the
one-train-at-a-time lock and how a landing run is recognised by its title, the release of a
train for every outcome, the refusals that drop a PR from the queue, and recovery from a
landing run that never released the lock.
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
    if data.get("runs_broken"):
        sys.exit(1)
    assert opt("--event") == "workflow_dispatch" and "displayTitle" in opt("--json")
    sys.stdout.write(json.dumps(data["runs"]))
elif args[:2] == ["workflow", "run"]:
    data["dispatched"].append(args[2:])
    if args[2] == "lean.yml":
        # Same title rule as `run-name:` in lean.yml.
        fields = dict(a.split("=", 1) for a in args if "=" in a)
        title = "Verify " + opt("--ref")
        if fields.get("land") == "true":
            title = "Landing train " + (fields.get("members") or "#" + fields.get("pr", ""))
        data["runs"].insert(0, {"status": "in_progress", "conclusion": "",
                                "headBranch": opt("--ref"), "displayTitle": title})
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
        self.write({"clock": 0, "prs": {}, "events": {}, "statuses": {}, "runs": [],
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

    def run(self, *argv: str, now: str | None = None, ok: bool = True,
            **extra_env: str) -> str:
        env = dict(self.env, **extra_env)
        if now:
            env["LAND_QUEUE_NOW"] = now
        res = subprocess.run([sys.executable, str(QUEUE), *argv], env=env, text=True,
                             capture_output=True)
        assert (res.returncode == 0) == ok, (argv, res.stdout, res.stderr)
        return res.stdout

    def trains(self) -> list[str]:
        """The `train=` argument of every landing dispatch, each of them on trunk."""
        out = []
        for d in self.read()["dispatched"]:
            if d[0] == "lean.yml" and "land=true" in d:
                assert d[d.index("--ref") + 1] == "main", d
                out.append(next(a for a in d if a.startswith("train="))[len("train="):])
        return out

    def labels(self, number: int) -> list[str]:
        return self.read()["prs"][str(number)]["labels"]

    def comments(self, number: int) -> str:
        return "\n".join(body for n, body in self.read()["comments"] if n == number)

    def finish_run(self, conclusion: str = "failure") -> None:
        self.edit(lambda d: [r.update(status="completed", conclusion=conclusion)
                             for r in d["runs"] if r["status"] != "completed"])

    def merge(self, *numbers: int) -> None:
        self.edit(lambda d: [d["prs"][str(n)].update(state="MERGED") for n in numbers])

    def plan(self, *lines: str) -> str:
        path = self.state.parent / "train-plan"
        path.write_text("".join(line + "\n" for line in lines))
        return str(path)

    def release(self, train: str, verify: str, outcomes: str = "", plan: str = "") -> str:
        self.finish_run("success" if verify == "success" else "failure")
        return self.run("release-train", train, verify, outcomes, plan,
                        CHECK_URL="https://example.test/run/1")


def car(number: int, ch: str) -> str:
    return f"{number}:{sha(ch)}"


def test_train_order_lock_release_and_requeue(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(11, "codex-aaaa/one", sha("a"), "gemini-cc8d")
    h.add_pr(12, "gemini-cc8d/two", sha("b"), "codex-7f3a")
    h.add_pr(13, "codex-bbbb/three", sha("c"), "claude-64ee")
    # Queue order is the order of the /land requests, not the PR number.
    h.run("enqueue", "12", sha("b"))
    h.run("enqueue", "11", sha("a"))
    assert "started landing train #12 #11" in h.run("next", LAND_TRAIN_MAX="2")
    assert h.trains() == [car(12, "b") + "," + car(11, "a")]
    assert "members=#12 #11" in h.read()["dispatched"][-1]
    assert h.labels(12) == ["LAND:" + sha("b"), "LANDING"]
    assert h.labels(11) == ["LAND:" + sha("a"), "LANDING"]
    assert "in a landing train with #11" in h.comments(12)
    assert "in a landing train with #12" in h.comments(11)
    # While that check runs, nothing else starts, however often the dispatcher fires.
    assert "busy" in h.run("next")
    h.run("enqueue", "13", sha("c"))
    assert "busy" in h.run("next")
    assert len(h.trains()) == 1

    # Trunk moved under the train: both keep their labels and travel again, ahead of 13.
    train = h.trains()[0]
    h.release(train, "success", "12:requeue,11:requeue", h.plan(car(12, "b") + ":merged",
                                                               car(11, "a") + ":merged"))
    assert h.labels(12) == ["LAND:" + sha("b")] and h.labels(11) == ["LAND:" + sha("a")]
    assert h.read()["dispatched"][-1][0] == "land.yml"
    assert "started landing train #12 #11" in h.run("next", LAND_TRAIN_MAX="2")

    # They land. The queue moves on in request order.
    h.release(train, "success", "12:landed,11:landed")
    h.merge(11, 12)
    assert "LAND:" + sha("b") not in h.read()["repo_labels"]
    assert "LAND:" + sha("a") not in h.read()["repo_labels"]
    assert h.labels(11) == [] and h.labels(12) == []
    out = h.run("next")
    assert "started landing train #13" in out
    assert "verifying the tree merged into `main`" in h.comments(13)
    # A PR that was checked alone and failed leaves the queue.
    h.release(car(13, "c"), "failure", "", h.plan(car(13, "c") + ":merged"))
    assert h.labels(13) == []
    assert "did not pass" in h.comments(13)
    assert "idle" in h.run("next")
    assert h.trains() == [train, train, car(13, "c")]


def test_train_size_limit(tmp: Path) -> None:
    h = Harness(tmp)
    chars = "0123456789"
    for i, ch in enumerate(chars):
        h.add_pr(60 + i, f"codex-aaaa/t{i}", sha(ch), "gemini-cc8d")
    for i in (3, 1, 2, 0, 4, 5, 6, 7, 8, 9):
        h.run("enqueue", str(60 + i), sha(chars[i]))
    # Default size is six, in queue order.
    assert "started landing train #63 #61 #62 #60 #64 #65" in h.run("next")
    assert h.trains()[0].split(",") == [car(60 + i, chars[i]) for i in (3, 1, 2, 0, 4, 5)]
    assert h.labels(66) == ["LAND:" + sha("6")]
    h.release(h.trains()[0], "success", "63:landed,61:landed,62:landed,60:landed,64:landed,"
                                        "65:landed")
    h.merge(60, 61, 62, 63, 64, 65)
    assert "started landing train #66 #67 #68\n" in h.run("next", LAND_TRAIN_MAX="3")
    h.release(h.trains()[1], "success", "66:landed,67:landed,68:landed")
    h.merge(66, 67, 68)
    # A size of one is the old one-at-a-time queue; nonsense falls back to the default.
    assert "started landing train #69\n" in h.run("next", LAND_TRAIN_MAX="bogus")


def test_solo_members_travel_alone(tmp: Path) -> None:
    h = Harness(tmp)
    for n, ch in ((71, "a"), (72, "b"), (73, "c"), (74, "d")):
        h.add_pr(n, f"codex-aaaa/s{n}", sha(ch), "gemini-cc8d")
        h.run("enqueue", str(n), sha(ch))
    h.edit(lambda d: (d["repo_labels"].append("LAND-SOLO"),
                      d["prs"]["71"]["labels"].append("LAND-SOLO"),
                      d["prs"]["73"]["labels"].append("LAND-SOLO")))
    # A solo PR at the head of the queue is the whole train.
    assert "started landing train #71\n" in h.run("next")
    h.release(car(71, "a"), "success", "71:landed")
    assert h.labels(71) == []                              # the mark goes when it lands
    h.merge(71)
    # A solo PR further back ends the train before it; nobody overtakes it.
    assert "started landing train #72\n" in h.run("next")
    h.release(car(72, "b"), "success", "72:landed")
    h.merge(72)
    assert "started landing train #73\n" in h.run("next")
    # Trunk moved: it keeps its place and still travels alone.
    h.release(car(73, "c"), "success", "73:requeue")
    assert h.labels(73) == ["LAND:" + sha("c"), "LAND-SOLO"]
    assert "started landing train #73\n" in h.run("next")
    h.release(car(73, "c"), "failure")
    assert h.labels(73) == [] and "did not pass" in h.comments(73)
    assert "started landing train #74\n" in h.run("next")
    # A new /land on a new commit clears the mark too.
    h.add_pr(75, "codex-aaaa/s75", sha("e"), "gemini-cc8d")
    h.run("enqueue", "75", sha("e"))
    h.edit(lambda d: (d["prs"]["75"]["labels"].append("LAND-SOLO"),
                      d["prs"]["75"].update(headRefOid=sha("f"))))
    h.run("enqueue", "75", sha("f"))
    assert h.labels(75) == ["LAND:" + sha("f")]


def test_release_train_outcomes(tmp: Path) -> None:
    h = Harness(tmp)
    letters = {81: "a", 82: "b", 83: "c", 84: "d", 85: "e", 86: "f"}
    for n, ch in letters.items():
        h.add_pr(n, f"codex-aaaa/r{n}", sha(ch), "gemini-cc8d")
        h.run("enqueue", str(n), sha(ch))
    assert "started landing train #81 #82 #83 #84 #85 #86" in h.run("next")
    train = h.trains()[0]
    # 81 lands, 82 is requeued, 83 stopped the train at the push, 84 conflicts with trunk,
    # 85 conflicts only with a member ahead of it, 86 moved.
    plan = h.plan(car(81, "a") + ":merged", car(82, "b") + ":merged", car(83, "c") + ":merged",
                  car(84, "d") + ":skipped-conflict", car(85, "e") + ":skipped-train-conflict",
                  car(86, "f") + ":skipped-moved", "not a plan line", "99:" + sha("9") + ":merged")
    out = h.release(train, "success", "81:landed,82:requeue,83:dropped,84:landed;rm -rf", plan)
    assert h.labels(81) == []
    assert h.labels(82) == ["LAND:" + sha("b")]
    assert h.labels(83) == [] and "passed but the PR was not landed" in h.comments(83)
    assert h.labels(84) == [] and "does not merge cleanly into trunk" in h.comments(84)
    assert h.labels(85) == ["LAND:" + sha("e")]
    assert h.labels(86) == [] and "its head moved" in h.comments(86)
    assert "Removed from" not in h.comments(82) + h.comments(85)
    assert "released PR #84 (skipped)" in out and "released PR #85 (requeue)" in out
    assert h.read()["dispatched"][-1][0] == "land.yml"
    for n in letters:
        assert "LANDING" not in h.labels(n)
    h.merge(81)
    # A train that is not `<pr>:<sha>,...` is refused.
    h.run("release-train", "x", "success", "", "", ok=False)
    h.run("release-train", train + ",", "success", "", "", ok=False)


def test_failed_train_is_retried_one_by_one(tmp: Path) -> None:
    h = Harness(tmp)
    for n, ch in ((91, "a"), (92, "b"), (93, "c"), (94, "d")):
        h.add_pr(n, f"codex-aaaa/g{n}", sha(ch), "gemini-cc8d")
        h.run("enqueue", str(n), sha(ch))
    assert "started landing train #91 #92 #93 #94" in h.run("next")
    train = h.trains()[0]
    # A gate failed on the tree of 91 + 92 + 94; 93 had been skipped at the merge step.
    plan = h.plan(car(91, "a") + ":merged", car(92, "b") + ":merged",
                  car(93, "c") + ":skipped-conflict", car(94, "d") + ":merged")
    h.release(train, "failure", "", plan)
    for n, ch in ((91, "a"), (92, "b"), (94, "d")):
        assert h.labels(n) == ["LAND:" + sha(ch), "LAND-SOLO"], (n, h.labels(n))
        assert "checked again on its own" in h.comments(n)
        assert "Removed from" not in h.comments(n)
    assert "with #92 #94 did not pass" in h.comments(91)
    assert h.labels(93) == [] and "does not merge cleanly" in h.comments(93)

    # Each is then checked alone. The one that fails alone is the culprit and leaves.
    assert "started landing train #91\n" in h.run("next")
    h.release(car(91, "a"), "success", "91:landed", h.plan(car(91, "a") + ":merged"))
    h.merge(91)
    assert h.labels(91) == []
    assert "started landing train #92\n" in h.run("next")
    h.release(car(92, "b"), "failure", "", h.plan(car(92, "b") + ":merged"))
    assert h.labels(92) == [] and "did not pass" in h.comments(92)
    assert "started landing train #94\n" in h.run("next")
    h.release(car(94, "d"), "cancelled")
    assert h.labels(94) == []
    assert h.trains() == [train, car(91, "a"), car(92, "b"), car(94, "d")]


def test_failed_train_without_a_plan_unlocks_everyone(tmp: Path) -> None:
    h = Harness(tmp)
    for n, ch in ((101, "a"), (102, "b"), (103, "c")):
        h.add_pr(n, f"codex-aaaa/p{n}", sha(ch), "gemini-cc8d")
        h.run("enqueue", str(n), sha(ch))
    assert "started landing train #101 #102 #103" in h.run("next")
    # The verify job broke before it wrote anything (or the artifact was lost).
    h.release(h.trains()[0], "failure", "", str(tmp / "missing"))
    for n, ch in ((101, "a"), (102, "b"), (103, "c")):
        assert h.labels(n) == ["LAND:" + sha(ch), "LAND-SOLO"]
    assert "started landing train #101\n" in h.run("next")
    h.release(car(101, "a"), "failure")
    assert h.labels(101) == []
    # In the next train two members are skipped at the merge step, so the gates ran on one
    # PR alone: that one has failed, and is not retried.
    h.edit(lambda d: [d["prs"][n].update(labels=[x for x in d["prs"][n]["labels"]
                                                 if x != "LAND-SOLO"]) for n in ("102", "103")])
    h.add_pr(104, "codex-aaaa/p104", sha("d"), "gemini-cc8d")
    h.run("enqueue", "104", sha("d"))
    assert "started landing train #102 #103 #104" in h.run("next")
    plan = h.plan(car(102, "b") + ":skipped-moved", car(103, "c") + ":merged",
                  car(104, "d") + ":skipped-invalid")
    h.release(h.trains()[-1], "failure", "", plan)
    assert h.labels(103) == [] and "did not pass" in h.comments(103)
    assert h.labels(102) == [] and h.labels(104) == []
    assert "no longer an open pull request" in h.comments(104)
    # Verification passed but the finish job reported nothing: nobody stays locked or queued.
    h.add_pr(105, "codex-aaaa/p105", sha("e"), "gemini-cc8d")
    h.add_pr(106, "codex-aaaa/p106", sha("f"), "gemini-cc8d")
    h.run("enqueue", "105", sha("e"))
    h.run("enqueue", "106", sha("f"))
    assert "started landing train #105 #106" in h.run("next")
    h.edit(lambda d: d["prs"]["106"].update(labels=["LAND:" + sha("1"), "LANDING"]))
    out = h.release(h.trains()[-1], "success")
    assert h.labels(105) == [] and "passed but the PR was not landed" in h.comments(105)
    # 106 was queued again at a new commit meanwhile: it is unlocked and nothing else.
    assert "released PR #106: no longer queued" in out
    assert h.labels(106) == ["LAND:" + sha("1")]


def test_legacy_single_release(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(111, "codex-aaaa/legacy", sha("a"), "gemini-cc8d")
    h.add_pr(112, "codex-aaaa/next", sha("b"), "gemini-cc8d")
    h.run("enqueue", "111", sha("a"))
    assert "started landing train #111" in h.run("next")
    h.run("enqueue", "112", sha("b"))
    h.finish_run("success")
    h.run("release", "111", sha("a"), "requeue")
    assert h.labels(111) == ["LAND:" + sha("a")]
    h.run("release", "111", sha("a"), "failed")
    assert h.labels(111) == [] and "did not pass" in h.comments(111)
    assert h.read()["dispatched"][-1][0] == "land.yml"
    assert "started landing train #112" in h.run("next")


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
    h.add_pr(29, "codex-aaaa/fine", sha("a"), "gemini-cc8d")
    for n, c in ((21, "1"), (22, "2"), (23, "3"), (24, "4"), (25, "5"), (26, "6"), (28, "8"),
                 (27, "7"), (29, "a")):
        h.run("enqueue", str(n), sha(c))

    def spoil(d: dict) -> None:
        d["prs"]["21"]["headRefOid"] = sha("9")                     # pushed after /land
        d["prs"]["24"]["labels"].append("HOLD:gemini-cc8d")
        d["prs"]["28"]["mergeable"] = "CONFLICTING"           # trunk moved after /land
        d["statuses"][sha("6")].insert(0, {"context": "Independent review", "state": "failure",
                                           "description": "[claude-64ee] block: wrong"})
        d["repo_labels"].append("LAND-SOLO")
        d["prs"]["22"]["labels"].append("LAND-SOLO")
    h.edit(spoil)

    # The train is made of the valid ones only; the others leave the queue with a reason.
    assert "started landing train #27 #29" in h.run("next")
    assert h.trains() == [car(27, "7") + "," + car(29, "a")]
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


def test_landing_run_is_recognised_by_its_title(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(121, "codex-aaaa/a", sha("a"), "gemini-cc8d")
    h.add_pr(122, "codex-aaaa/b", sha("b"), "gemini-cc8d")
    h.add_pr(123, "codex-aaaa/c", sha("c"), "gemini-cc8d")
    h.run("enqueue", "121", sha("a"))
    h.run("enqueue", "122", sha("b"))
    assert "started landing train #121 #122" in h.run("next")
    assert h.read()["runs"][0]["displayTitle"] == "Landing train #121 #122"
    h.run("enqueue", "123", sha("c"))
    late = "2026-01-01T03:00:00Z"
    # However old the lock, an active landing run on trunk means busy.
    assert "busy: a landing check is running" in h.run("next", now=late)
    # If the runs cannot be listed, nothing is concluded from that.
    h.edit(lambda d: d.update(runs_broken=True))
    assert "busy: cannot list" in h.run("next", now=late)
    h.edit(lambda d: d.update(runs_broken=False))
    # The landing run ended green without a report. Ordinary trunk verification is running on
    # the same branch, and so is a dispatched run on an unrelated branch: neither is a landing.
    h.finish_run("success")
    h.edit(lambda d: (
        d["runs"].insert(0, {"status": "in_progress", "conclusion": "", "headBranch": "main",
                             "displayTitle": "Verify main"}),
        d["runs"].insert(0, {"status": "queued", "conclusion": "", "headBranch": "codex-zz/x",
                             "displayTitle": "Landing train #121"})))
    out = h.run("next", now=late)
    assert "busy" not in out, out
    assert out.count("kept in the queue") == 2
    assert "started landing train #121 #122 #123" in out
    # A locked PR whose landing was started by an older lean.yml runs on its own branch.
    h.edit(lambda d: d["runs"].insert(0, {"status": "in_progress", "conclusion": "",
                                          "headBranch": "codex-aaaa/b", "displayTitle": "x"}))
    h.finish_run("failure")
    h.edit(lambda d: d["runs"][0].update(status="in_progress", conclusion=""))
    assert "busy: a landing check is running" in h.run("next", now="2026-01-01T06:00:00Z")


def test_stale_lock_is_reaped(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(41, "codex-aaaa/crashed", sha("a"), "gemini-cc8d")
    h.add_pr(42, "codex-aaaa/waiting", sha("b"), "gemini-cc8d")
    h.add_pr(43, "codex-aaaa/crashed-too", sha("c"), "gemini-cc8d")
    h.run("enqueue", "41", sha("a"))
    h.run("enqueue", "43", sha("c"))
    assert "started landing train #41 #43" in h.run("next")
    h.run("enqueue", "42", sha("b"))
    h.edit(lambda d: (d["repo_labels"].append("LAND-SOLO"),
                      d["prs"]["43"]["labels"].append("LAND-SOLO")))
    # The run was cancelled before its release job could run.
    h.finish_run()
    # Just after dispatch the run may not be listed yet, so a fresh lock still counts as busy.
    assert "busy" in h.run("next", now="2026-01-01T00:01:00Z")
    out = h.run("next", now="2026-01-01T00:10:00Z")
    assert "reaped stale landing lock on PR #41" in out
    assert "reaped stale landing lock on PR #43" in out
    assert "started landing train #42" in out
    assert h.labels(41) == [] and h.labels(43) == []
    assert h.labels(42) == ["LAND:" + sha("b"), "LANDING"]
    for n in (41, 43):
        assert "ended without landing" in h.comments(n)


def test_stale_lock_after_green_check_keeps_place(tmp: Path) -> None:
    h = Harness(tmp)
    h.add_pr(51, "codex-aaaa/old-branch", sha("a"), "gemini-cc8d")
    h.add_pr(52, "codex-aaaa/waiting", sha("b"), "gemini-cc8d")
    h.add_pr(53, "codex-aaaa/never-ran", sha("c"), "gemini-cc8d")
    h.run("enqueue", "51", sha("a"))
    h.run("enqueue", "52", sha("b"))
    assert "started landing train #51 #52" in h.run("next")
    # The check passed, the PRs are still open, and nothing reported. A third PR carries a
    # lock that no landing run ever named: each locked PR is judged by its own latest run.
    h.finish_run("success")
    h.run("enqueue", "53", sha("c"))
    h.edit(lambda d: d["prs"]["53"]["labels"].append("LANDING"))
    out = h.run("next", now="2026-01-01T00:10:00Z")
    assert out.count("kept in the queue") == 2 and "started landing train #51 #52" in out, out
    assert "reaped stale landing lock on PR #53\n" in out
    assert h.labels(51) == ["LAND:" + sha("a"), "LANDING"]
    assert h.labels(53) == [] and "ended without landing" in h.comments(53)
    assert h.trains() == [car(51, "a") + "," + car(52, "b")] * 2
    # If one has since become unlandable, the usual checks drop it and the queue moves on.
    h.finish_run("success")
    h.edit(lambda d: d["prs"]["51"]["labels"].append("WIP"))
    out = h.run("next", now="2026-01-01T00:20:00Z")
    assert "dropped PR #51" in out and "started landing train #52" in out, out


def main() -> int:
    tests = (test_train_order_lock_release_and_requeue, test_train_size_limit,
             test_solo_members_travel_alone, test_release_train_outcomes,
             test_failed_train_is_retried_one_by_one,
             test_failed_train_without_a_plan_unlocks_everyone, test_legacy_single_release,
             test_refusals_drop_from_queue, test_enqueue_supersedes_and_validates,
             test_landing_run_is_recognised_by_its_title, test_stale_lock_is_reaped,
             test_stale_lock_after_green_check_keeps_place)
    for test in tests:
        with tempfile.TemporaryDirectory(prefix="aj_land_queue_") as tmp:
            test(Path(tmp))
    print(f"OK: all {len(tests)} landing-queue tests passed (train order and size, solo "
          "retries, lock by run title, release outcomes, refusals, stale-lock recovery).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
