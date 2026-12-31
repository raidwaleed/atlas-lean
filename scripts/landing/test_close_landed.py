#!/usr/bin/env python3
"""Tests for scripts/landing/close_landed.py, with a fake `gh`, and for the form of landed-prs.tsv.

    python3 -m unittest discover -s scripts/landing -p test_close_landed.py -v
"""

from __future__ import annotations

import contextlib
import io
import itertools
import json
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import close_landed  # noqa: E402

OTHER = "f" * 40
LONG_AGO = "2020-01-01T00:00:00Z"
CLOSED = {"state": "CLOSED", "closed": LONG_AGO}
EVENTS = {"REOPENED_EVENT": "ReopenedEvent", "READY_FOR_REVIEW_EVENT": "ReadyForReviewEvent",
          "HEAD_REF_FORCE_PUSHED_EVENT": "HeadRefForcePushedEvent"}


def listed(count: int, note: str = "") -> list[close_landed.Row]:
    """The rows of pull requests 1 to *count*."""
    return [close_landed.Row(str(n), f"a{n:039}", f"b{n:039}", note) for n in range(1, count + 1)]


class GitHub:
    """What `gh api` answers. Every row is due until a test changes that. `after_look` runs after each query, and
    `on_close` right before each close. `now` is the time in seconds, and each request takes `lasts`. The next `slow`
    questions fail with `error`, as each query for the events or comments of more than ten pull requests does."""

    def __init__(self, rows: list[close_landed.Row]) -> None:
        self.rows = rows
        self.pulls = {row.pr: {"state": "OPEN", "draft": False, "head": row.head, "reopened": "", "ready": "",
                               "pushes": 0, "comments": [], "closed": None} for row in rows}
        # The dates say when, if ever. After all that, its head was moved by force *pushes* times.
        self.commits = {row.commit: {"status": "behind", "base": row.commit, "parents": 1} for row in rows
                        if row.commit != "-"}
        self.start()
        self.after_look = self.on_close = lambda: None
        self.now, self.lasts, self.slow, self.error = 1_800_000_000, 0, 0, b"gh: HTTP 502\n"

    def start(self) -> None:
        """Forget what the last run asked for: the pull requests in each query that was answered, by what it was for."""
        self.asked: dict[str, list[list[str]]] = {"state": [], "events": [], "comments": [], "one": []}
        self.writes: list[str] = []
        self.failed: list[int] = []  # how many pull requests each question was about that failed

    def looks(self) -> int:
        return sum(map(len, self.asked.values()))

    def run(self, argv: list[str], **options: object) -> subprocess.CompletedProcess:
        assert isinstance(argv, list) and argv[:2] == ["gh", "api"]
        assert options == {"check": True, "capture_output": True}
        self.now += self.lasts
        path, given = argv[2].removeprefix(close_landed.REPO), argv[3:]
        numbers = re.findall(r"p(\d+): pullRequest\(number: \1\)", given[1]) if path == "graphql" else []
        heavy = len(numbers) > 10 and re.search("timelineItems|comments", given[1])
        if heavy or self.slow and (numbers or path.startswith("/compare/")):
            self.slow -= not heavy
            self.failed.append(len(numbers))
            raise subprocess.CalledProcessError(1, argv, b"{}", self.error)
        if numbers:
            answer = self.look(given[1], numbers)
        elif path.startswith("/compare/main..."):
            commit = self.commits[path.removeprefix("/compare/main...")]
            answer = {"status": commit["status"],
                      "merge_base_commit": {"sha": commit["base"], "parents": [{}] * commit["parents"]}}
        else:
            answer = self.write(path, given)
        return subprocess.CompletedProcess(argv, 0, json.dumps(answer).encode(), b"")

    def look(self, query: str, numbers: list[str]) -> dict:
        events = re.findall(r"timelineItems\(itemTypes: \[([A-Z_, ]+)\], (first|last): (\d+)\)", query)
        comments = re.findall(r"comments\(last: (\d+)\)", query)
        state = "state isDraft headRefOid closedAt" in query
        kind = ("one" if state else "events") if events else "comments" if comments else "state"
        assert kind != "one" or len(numbers) == 1
        self.asked[kind].append(numbers)
        found = {}
        for number in numbers:
            pull = self.pulls.get(number)
            found[f"p{number}"] = answer = pull and {}
            if pull and state:
                answer.update(state=pull["state"], isDraft=pull["draft"], headRefOid=pull["head"],
                              closedAt=pull["closed"])
            if pull and events:  # what makes a pull request due is a push for every other one
                kinds, side, most = events[0]
                happened = sorted((date, kind) for date, kind in (
                    (LONG_AGO, "READY_FOR_REVIEW_EVENT"), (pull["reopened"], "REOPENED_EVENT"),
                    (pull["ready"], ("READY_FOR_REVIEW_EVENT", "HEAD_REF_FORCE_PUSHED_EVENT")[int(number) % 2]),
                ) if date and kind in kinds.split(", "))
                if "HEAD_REF_FORCE_PUSHED_EVENT" in kinds:
                    happened += [(happened[-1][0], "HEAD_REF_FORCE_PUSHED_EVENT")] * pull["pushes"]
                happened = happened[:int(most)] if side == "first" else happened[-int(most):]
                answer["timelineItems"] = {"nodes": [
                    {**({"__typename": EVENTS[kind]} if "__typename" in query else {}),
                     **({"createdAt": date} if f"... on {EVENTS[kind]} {{ createdAt }}" in query else {})}
                    for date, kind in happened]}
            if pull and comments:
                answer["comments"] = {"nodes": [{"body": body} for body in pull["comments"][-int(comments[0]):]]}
        self.after_look()
        return {"data": {"repository": found}}

    def write(self, path: str, given: list[str]) -> dict:
        _, kind, number, *_ = path.split("/")
        pull = self.pulls[number]
        if kind == "issues":
            assert path.endswith("/comments") and given[0] == "-f"
            pull["comments"].append(given[1].removeprefix("body="))
            self.writes.append(f"comment {number}")
            return {}
        assert given[:3] == ["-X", "PATCH", "-f"]
        state = given[3].removeprefix("state=")
        if state == "closed":
            self.on_close()
        now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.now))
        if state == "open":
            pull["reopened"] = pull["reopened"] or now
        pull["closed"] = now if state == "closed" else None
        pull["state"] = state.upper()
        self.writes.append(f"{state} {number}")
        return {"state": state, "head": {"sha": pull["head"]}}


class CloseLanded(unittest.TestCase):
    def run_script(self, github: GitHub) -> list[str]:
        """The changes that one run of the script makes, each followed by a second's pause. A second also passes before
        each query for a hundred rows, or for the events or comments of ten, but the first of the hundreds and of the
        comments. After each 502, five seconds pass."""
        github.start()
        with tempfile.TemporaryDirectory() as temp, contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()), mock.patch.multiple(close_landed.Run, writes=0, slow=0), \
                mock.patch.object(subprocess, "run", github.run), mock.patch("time.sleep") as sleep, \
                mock.patch("time.time", lambda: github.now), mock.patch("time.monotonic", lambda: github.now), \
                mock.patch.object(close_landed, "LIST", Path(temp) / "list.tsv"):
            lines = ["\t".join(row) for row in [close_landed.Row._fields, *github.rows]]
            close_landed.LIST.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")
            close_landed.main()
        pauses = [call.args[0] for call in sleep.mock_calls]
        self.assertEqual(pauses.count(5), len(github.failed))
        if not github.failed:
            state, events, comments, _ = map(len, github.asked.values())
            self.assertEqual(pauses, [1] * (len(github.writes) + state - 1 + events + max(comments - 1, 0)))
        return github.writes

    def test_the_comment_says_how_the_change_got_on_main(self):
        [row] = listed(1)
        landed = f"This change has landed on main as {row.commit}."
        for commit, note, comment in (
                (row.commit, "", landed), (row.commit, "Except one page.", f"{landed} Except one page."),
                ("-", "See A.lean.", "The content of this change is already on main. See A.lean.")):
            github = GitHub([row._replace(commit=commit, note=note)])
            self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])
            self.assertEqual(github.pulls["1"]["comments"], [comment])
            self.assertEqual(self.run_script(github), [])

    def test_a_pull_request_that_is_not_due_is_left_alone(self):
        first, last = listed(2, "Except one page.")
        for row, change in itertools.product((first, first._replace(commit="-")), (
                {"state": "CLOSED"}, {"state": "MERGED"}, {"draft": True}, {"head": OTHER}, {"reopened": LONG_AGO})):
            with self.subTest(row=row, change=change):
                github = GitHub([row, last])
                github.pulls["1"].update(change)
                self.assertEqual(self.run_script(github), ["comment 2", "closed 2"])
            # The script looks four times: at the state, at the events, before the comment and before the close.
            for looks, writes in ((1, []), (2, []), (3, ["comment 1"])):
                with self.subTest(row=row, change=change, after_looks=looks):
                    github = GitHub([row, last])
                    github.after_look = lambda: github.looks() == looks and github.pulls["1"].update(change)
                    self.assertEqual(self.run_script(github), writes + ["comment 2", "closed 2"])

    def test_the_commit_must_be_on_main_with_one_parent(self):
        for change in ({"status": "ahead"}, {"status": "diverged"}, {"base": OTHER}, {"parents": 0}, {"parents": 2}):
            with self.subTest(change=change):
                github = GitHub(listed(2))
                github.commits[github.rows[0].commit].update(change)
                self.assertEqual(self.run_script(github), ["comment 2", "closed 2"])
        github = GitHub(listed(1))
        github.commits[github.rows[0].commit]["status"] = "identical"  # it is the tip of main
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])

    def test_a_bad_row_anywhere_stops_the_run_before_its_first_request(self):
        for bad in ({"pr": "0"}, {"pr": "1x"}, {"head": "a" * 39}, {"head": "A" * 40}, {"commit": "b" * 41},
                    {"commit": "g" * 40}, {"commit": "", "note": "See A.lean."}, {"commit": "-"},
                    {"commit": "-", "note": " "}, {"note": "x" * 601}, {"note": "One.\nTwo."}, {"note": "One.\tTwo."},
                    {"note": "Thanks, @someone."}, {"note": "See https://example.invalid."},
                    {"note": "See www.example.invalid."}, {"note": "See [A](/A)."}, {"note": "See #1."},
                    {"note": "See GH-1."}, {"note": "One zero-width\u200bspace."}):
            with self.subTest(bad=bad):
                first, last = listed(2)
                github = GitHub([first, last._replace(**bad)])
                with self.assertRaises(SystemExit):
                    self.run_script(github)
                self.assertEqual(github.looks(), 0)
        github = GitHub(listed(1, "#GH-" + "x" * 596))
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])

    def test_a_list_over_the_limit_stops_the_run_before_its_first_request(self):
        github = GitHub(listed(3))
        with mock.patch.object(close_landed, "MOST", 2):
            with self.assertRaises(SystemExit):
                self.run_script(github)
            self.assertEqual(github.looks(), 0)
            github.rows.pop()
            self.assertEqual(self.run_script(github)[:2], ["comment 1", "closed 1"])

    def test_a_run_closes_50_at_most(self):
        github = GitHub(listed(55 + 5))
        for n in range(1, 6):
            github.pulls[str(n)].update(CLOSED)
        for closes in (50, 5, 0):
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)

    def test_no_close_starts_after_eight_minutes(self):
        for lasts, closes in ((28, 4), (29, 3)):  # two requests read the list, and each close takes five
            github = GitHub(listed(5))
            github.lasts = lasts
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)
        github = GitHub(listed(700))
        for n in range(1, 651):
            github.pulls[str(n)].update(CLOSED)
        for lasts, hundreds, closes in ((97, 5, 0), (40, 7, 1)):  # to read the list takes longer than that, or as long
            github.lasts = lasts
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)
            self.assertEqual(len(github.asked["state"]), hundreds)

    def test_the_first_five_go_alone_and_the_others_an_hour_later(self):
        github = GitHub(listed(6))
        github.pulls["1"].update(CLOSED)
        self.assertEqual(self.run_script(github), [f"{did} {n}" for n in range(2, 6) for did in ("comment", "closed")])
        github.now += 60 * 60 - 1
        self.assertEqual(self.run_script(github), [])
        github.now += 1
        self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])
        github = GitHub(listed(6))
        self.run_script(github)
        github.now += 30 * 60
        for n in range(1, 6):  # somebody reopens all five
            github.write(f"/pulls/{n}", ["-X", "PATCH", "-f", "state=open"])
        github.now += 60 * 60 - 1
        self.assertEqual(self.run_script(github), [])
        github.now += 1
        self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])

    def test_the_others_wait_while_none_of_the_first_five_was_closed_or_reopened(self):
        for change in ({"draft": True}, {"head": OTHER}, "their commits are not on main"):
            for first in (CLOSED, {"reopened": LONG_AGO}):
                with self.subTest(change=change, first=first):
                    github = GitHub(listed(6))
                    for row in github.rows[:5]:
                        if isinstance(change, dict):
                            github.pulls[row.pr].update(change)
                        else:
                            github.commits[row.commit]["status"] = "ahead"
                    self.assertEqual(self.run_script(github), [])
                    github.pulls["1"].update(first)
                    self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])

    def test_ten_pull_requests_that_are_open_again_after_the_comment_stop_the_script(self):
        for again in (9, 10):
            with self.subTest(again=again):
                github = GitHub(listed(5 + 13))
                for n in range(1, 6):
                    github.pulls[str(n)].update(CLOSED)
                github.pulls["18"]["draft"] = True
                self.run_script(github)
                github.pulls["18"]["draft"] = False
                for n in range(6, 18):  # all twelve were reopened, but some of them were closed again since
                    github.pulls[str(n)].update(state="OPEN" if n < 6 + again else "CLOSED", reopened=LONG_AGO)
                    github.pulls[str(n)]["comments"] += ["Thanks!"] * 19
                if again == 9:
                    self.assertEqual(self.run_script(github), ["comment 18", "closed 18"])
                    continue
                with self.assertRaises(SystemExit):
                    self.run_script(github)
                self.assertEqual(github.writes, [])
        for pushes in (98, 99, 100, 200):  # GitHub answers with the last 100 events at most
            github = GitHub(listed(5 + 11))
            for n in range(1, 6):
                github.pulls[str(n)].update(CLOSED)
            github.pulls["16"]["draft"] = True
            self.run_script(github)
            github.pulls["16"]["draft"] = False
            for n in range(6, 16):
                github.pulls[str(n)].update(state="OPEN", reopened=LONG_AGO, pushes=pushes)
            with self.subTest(pushes=pushes), self.assertRaises(SystemExit):
                self.run_script(github)
            self.assertEqual(github.writes, [])
        github = GitHub(listed(1))
        for pushes, writes in ((99, []), (98, ["comment 1", "closed 1"])):  # there's one more event before them
            github.pulls["1"]["pushes"] = pushes
            self.assertEqual(self.run_script(github), writes)
        github = GitHub(listed(11))
        for n in range(1, 11):  # these don't have the comment
            github.pulls[str(n)]["reopened"] = LONG_AGO
        self.assertEqual(self.run_script(github), ["comment 11", "closed 11"])

    def test_the_list_is_read_100_at_a_time_and_only_as_far_as_the_run_needs(self):
        github = GitHub(listed(503))
        for n in range(1, 81):
            github.pulls[str(n)].update(CLOSED)
        for n in range(201, 261):
            github.pulls[str(n)]["draft"] = True
        github.pulls["350"]["reopened"] = "2026-12-30T23:59:59Z"  # before the first run
        # The events are read for the drafts, and for the fifty that the run closes.
        for hundreds, last in ((2, 130), (2, 180), (3, 290), (4, 340), (4, 400)):
            still_open = [n for n in range(1, last + 1) if github.pulls[str(n)]["state"] == "OPEN"]
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), 50)
            self.assertEqual([len(numbers) for numbers in github.asked["state"]], [100] * hundreds)
            self.assertEqual(sum(github.asked["events"], []), [str(n) for n in still_open])
            self.assertEqual({len(numbers) for numbers in github.asked["events"]}, {10})
        github.pulls["350"]["reopened"] = ""
        for pull in github.pulls.values():
            pull.update(CLOSED)
        self.assertEqual(self.run_script(github), [])
        self.assertEqual([len(numbers) for numbers in github.asked["state"]], [100] * 5 + [3])
        self.assertEqual(sum(github.asked["state"], []), [row.pr for row in github.rows])
        self.assertEqual(github.looks(), 6)

    def test_a_run_closes_none_whose_events_it_has_not_read(self):
        github = GitHub(listed(70))
        for row in github.rows[:5]:
            github.pulls[row.pr].update(CLOSED)
        for row in github.rows[5:25]:
            github.commits[row.commit]["status"] = "ahead"  # so these are left alone, and 20 more could be closed
        self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), 30)
        self.assertEqual((github.writes[-1], github.asked["events"][-1][-1]), ("closed 55", "55"))

    def test_a_run_reads_on_until_50_were_due_before_the_first_run(self):
        for late, last in ((50, 200), (51, 210)):  # so many of the second hundred became due after it
            for date in ("2026-12-31T00:00:00Z", "2027-01-02T03:04:05Z"):
                with self.subTest(late=late, date=date):
                    github = GitHub(listed(300))
                    for n in range(1, 101):
                        github.pulls[str(n)].update(CLOSED)
                    for n in range(101, 301):
                        github.pulls[str(n)]["ready"] = date if n <= 100 + late else "2026-12-30T23:59:59Z"
                    self.assertEqual(self.run_script(github)[:2], ["comment 101", "closed 101"])
                    self.assertEqual(sum(github.asked["events"], []), [str(n) for n in range(101, last + 1)])

    def test_events_and_comments_are_read_10_at_a_time(self):
        github = GitHub(listed(150))
        for n in range(1, 113):
            github.pulls[str(n)]["reopened"] = LONG_AGO
        self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), 38)
        self.assertEqual([len(numbers) for numbers in github.asked["events"]], [10] * 15)
        self.assertEqual([len(numbers) for numbers in github.asked["comments"]], [10] * 11 + [2])
        github = GitHub(listed(600))
        for n in range(1, 601):  # one in 25 is open, so ten of them stand in more than two hundreds
            github.pulls[str(n)].update(CLOSED if n % 25 else {"draft": True})
        self.assertEqual(self.run_script(github), [])
        self.assertEqual([len(numbers) for numbers in github.asked["events"]], [10, 10, 4])

    def test_when_github_is_too_slow_the_run_asks_for_half_as_many_at_once(self):
        github = GitHub(listed(330))
        for n in range(1, 201):
            github.pulls[str(n)].update(CLOSED)
        for slow, failed, hundreds, tens in ((1, [100], [50] * 6, 5), (2, [100, 50], [25] * 12, 5),
                                             (3, [100, 50, 25], ([12] * 8 + [4]) * 3, 5)):
            github.slow, closes = slow, 50 if slow < 3 else 30
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)
            self.assertEqual(github.failed, failed)
            self.assertEqual([len(numbers) for numbers in github.asked["state"]][:len(hundreds)], hundreds)
            self.assertEqual({len(numbers) for numbers in github.asked["events"]}, {tens})

    def test_the_run_ends_when_github_was_too_slow_five_times(self):
        # That's an error only if the run has changed something. It is so before the first look, or after a change.
        for after, code in ((None, 0), ("comment 1", 1), ("closed 1", 1)):
            with self.subTest(after=after):
                github = GitHub(listed(3))
                github.slow = 0 if after else 9
                write = github.write

                def then_too_slow(path: str, given: list[str]) -> dict:
                    answer = write(path, given)
                    github.slow = 9 if github.writes[-1] == after else 0
                    return answer

                with mock.patch.object(github, "write", then_too_slow), self.assertRaises(SystemExit) as stop:
                    self.run_script(github)
                self.assertEqual((stop.exception.code, len(github.failed)), (code, 5))
                self.assertEqual(github.writes[-1:], [after] if after else [])

    def test_only_a_question_that_github_was_too_slow_for_is_asked_again(self):
        for error, again in (
                (b"gh: HTTP 502", True), (b"gh: HTTP 503\n", True), (b"gh: Timeout (HTTP 504)", True),
                (b"gh: HTTP 500", False), (b"gh: HTTP 403", False), (b"gh: Not Found", False), (b"", False)):
            for looks in range(4):  # the question that fails is the one for the state, the events, main or the comments
                with self.subTest(error=error, looks=looks):
                    github = GitHub(listed(1))
                    github.error, github.slow = error, int(looks == 0)
                    github.after_look = lambda: setattr(github, "slow", int(0 < looks == github.looks()))
                    if again:
                        self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])
                    else:
                        with self.assertRaises(subprocess.CalledProcessError):
                            self.run_script(github)
                        self.assertEqual(github.writes, ["comment 1"] if looks == 3 else [])
                    self.assertEqual(len(github.failed), 1)

    def test_a_change_is_never_sent_again(self):
        for fails, done in ((1, []), (2, ["comment 1"])):
            with self.subTest(fails=fails):
                github, sent = GitHub(listed(2)), []
                write = github.write

                def too_slow(path: str, given: list[str]) -> dict:
                    sent.append(path)
                    if len(sent) == fails:
                        raise subprocess.CalledProcessError(1, "gh", b"", b"gh: HTTP 502")
                    return write(path, given)

                with mock.patch.object(github, "write", too_slow), self.assertRaises(subprocess.CalledProcessError):
                    self.run_script(github)
                self.assertEqual((len(sent), github.writes), (fails, done))

    def test_all_that_the_script_ever_closed_are_counted_before_the_next_close(self):
        github = GitHub(listed(400))
        for n in range(1, 6):
            github.pulls[str(n)].update(CLOSED)
        github.pulls["30"]["draft"] = True
        for _ in range(4):
            self.run_script(github)
        self.assertEqual([github.pulls[n]["state"] for n in ("29", "30", "31", "206", "207")],
                         ["CLOSED", "OPEN", "CLOSED", "CLOSED", "OPEN"])
        github.pulls["30"]["draft"] = False  # so the first row that is due is far above the last closed ones
        for n in range(197, 207):
            github.write(f"/pulls/{n}", ["-X", "PATCH", "-f", "state=open"])
        with self.assertRaises(SystemExit):
            self.run_script(github)
        self.assertEqual(github.writes, [])

    def test_a_hundred_that_became_due_late_hides_nothing_that_was_closed_below_it(self):
        github = GitHub(listed(400))
        for n in range(1, 6):
            github.pulls[str(n)].update(CLOSED)
        for n in range(101, 201):
            github.pulls[str(n)]["draft"] = True
        for _ in range(3):
            self.run_script(github)
        self.assertEqual([github.pulls[n]["state"] for n in ("100", "101", "200", "201", "255", "256")],
                         ["CLOSED", "OPEN", "OPEN", "CLOSED", "CLOSED", "OPEN"])
        for n in range(101, 201):
            github.pulls[str(n)].update(draft=False, ready="2027-01-02T03:04:05Z")
        for n in range(201, 211):
            github.write(f"/pulls/{n}", ["-X", "PATCH", "-f", "state=open"])
        with self.assertRaises(SystemExit):
            self.run_script(github)
        self.assertEqual(github.writes, [])

    def test_a_run_that_failed_halfway_never_comments_twice(self):
        github = GitHub(listed(1))
        github.on_close = mock.Mock(side_effect=[subprocess.CalledProcessError(1, "gh", b"", b"gh: HTTP 500"), None])
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_script(github)
        self.assertEqual(github.writes, ["comment 1"])
        github.pulls["1"]["comments"] += ["Thanks!"] * 19
        self.assertEqual(self.run_script(github), ["closed 1"])

    def test_a_head_that_moves_during_the_close_reopens_the_pull_request_for_good(self):
        github = GitHub(listed(1))
        github.on_close = lambda: github.pulls["1"].update(head=OTHER)
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1", "open 1"])
        github.pulls["1"]["head"] = github.rows[0].head
        self.assertEqual(self.run_script(github), [])

    def test_an_unexpected_answer_stops_the_run(self):
        github = GitHub(listed(2))
        del github.pulls["1"]  # GitHub knows no such pull request
        with self.assertRaises(TypeError):
            self.run_script(github)
        self.assertEqual(github.writes, [])
        github = GitHub(listed(2))
        with mock.patch.object(github, "write", return_value={"state": "open"}), self.assertRaises(SystemExit):
            self.run_script(github)


class List(unittest.TestCase):
    def test_the_list_is_well_formed(self):
        header = close_landed.LIST.read_text(encoding="utf-8").splitlines()[0]
        self.assertEqual(header.split("\t"), list(close_landed.Row._fields))
        numbers = [row.pr for row in close_landed.read_list()]
        self.assertEqual(len(set(numbers)), len(numbers), "a pull request is listed twice")
        self.assertEqual(close_landed.MOST, len(numbers))


if __name__ == "__main__":
    unittest.main()
