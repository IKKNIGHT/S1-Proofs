"""Offline tests: python3 -m unittest discover -s tools/still_open/tests"""
import os
import sys
import unittest

HERE = os.path.dirname(__file__)
sys.path.insert(0, os.path.dirname(HERE))
import still_open as so  # noqa: E402


def fixture(name):
    with open(os.path.join(HERE, "fixtures", name), encoding="utf-8") as f:
        return f.read()


class ParseIds(unittest.TestCase):
    def test_families(self):
        cases = {
            "WOWII 358": ("wowii", "358"), "Graffiti.pc conjecture 169": ("wowii", "169"),
            "graffiti84": ("wowii", "84"), "Written on the Wall II #12": ("wowii", "12"),
            "Erdős #647": ("erdos", "647"), "erdos problem 1": ("erdos", "1"),
            "A262824": ("oeis", "A262824"), "oeis a1234": ("oeis", "A001234"), "Collatz": ("text", "Collatz"),
        }
        for raw, want in cases.items():
            p = so.parse_problem(raw)
            self.assertEqual((p.family, p.number), want, raw)


class Mentions(unittest.TestCase):
    def test_wowii_spellings(self):
        p = so.parse_problem("WOWII 358")
        for t in ["WOWII 358 is false", "wowii358/c/search.c", "Graffiti.pc Conjecture 358",
                  "Written on the Wall II, conjecture 358", "GraphConjecture358.lean"]:
            self.assertTrue(so.mentions(p, "", "graph " + t), t)
        for t in ["WOWII 3580", "WOWII 35", "conjecture 358 of Smith on graphs"]:
            self.assertFalse(so.mentions(p, "", t), t)

    def test_loose_match_needs_family_context(self):
        p = so.parse_problem("WOWII 358")
        self.assertTrue(so.mentions(p, "", "From Graffiti.pc. ... later, Conjecture 358 fails."))

    def test_non_math_files_ignored(self):
        p = so.parse_problem("WOWII 84")
        self.assertFalse(so.mentions(p, "labels.txt", "american graffiti 84 0.33"))

    def test_oeis(self):
        p = so.parse_problem("A262824")
        self.assertTrue(so.mentions(p, "", "conjecture in OEIS A262824"))
        self.assertFalse(so.mentions(p, "", "sequence A2628245"))


class Classify(unittest.TestCase):
    def test_disproof(self):
        p = so.parse_problem("WOWII 358")
        kinds, snip, _, _ = so.classify(p, "README.md", "We found a counterexample to WOWII 358: a 19-vertex tree.")
        self.assertIn("disproof", kinds)
        self.assertIn("counterexample", snip)

    def test_prove_or_disprove_is_not_a_claim(self):
        p = so.parse_problem("A262824")
        kinds, _, _, _ = so.classify(p, "task.md", "OEIS A262824 conjecture. task: prove-or-disprove")
        self.assertNotIn("disproof", kinds)

    def test_hedged(self):
        p = so.parse_problem("A262824")
        kinds, _, _, _ = so.classify(p, "notes.md", "A262824: no counterexample up to 10^7. This is computational "
                                                    "evidence, not a proof of the universal statement; it remains open.")
        self.assertIn("open", kinds)
        self.assertIn("partial", kinds)
        self.assertNotIn("proof", kinds)

    def test_lean_named_theorem(self):
        p = so.parse_problem("WOWII 169")
        src = "/-! Graffiti 169 -/\ntheorem conjecture169 (G : SimpleGraph V) : True := by\n  trivial\n"
        kinds, _, lean, thm = so.classify(p, "Proof169.lean", src)
        self.assertEqual((lean, thm), ("sorry-free", "conjecture169"))
        self.assertIn("proof", kinds)

    def test_lean_with_sorry(self):
        p = so.parse_problem("WOWII 84")
        src = "-- graffiti 84 graph\ntheorem conjecture84 : True := by\n  sorry\n"
        _, _, lean, thm = so.classify(p, "GraphConjecture84.lean", src)
        self.assertEqual((lean, thm), ("has sorry", ""))

    def test_sorry_in_comment_ignored(self):
        p = so.parse_problem("WOWII 84")
        src = "/- graffiti 84: earlier version had sorry -/\ntheorem graphConjecture84 : True := trivial\n"
        _, _, lean, thm = so.classify(p, "X.lean", src)
        self.assertEqual((lean, thm), ("sorry-free", "graphConjecture84"))

    def test_lean_names(self):
        p = so.parse_problem("Erdos 647")
        self.assertTrue(so.lean_name_matches(p, "erdos_647"))
        self.assertTrue(so.lean_name_matches(p, "Erdos647.main"))
        self.assertFalse(so.lean_name_matches(p, "dvd_2520_of_isErdos647Solution_of_gt_24"))
        self.assertFalse(so.lean_name_matches(p, "lemma6470"))


class Sources(unittest.TestCase):
    def test_fc_categories(self):
        cats = so.parse_fc_categories(fixture("fc_erdos_647.lean"))
        self.assertEqual(cats[0], ("research open", "erdos_647"))
        self.assertEqual(cats[1], ("research solved", "erdos_647.variants.twenty_four"))
        self.assertEqual(cats[2][0], "test")

    def test_erdos_yaml(self):
        y = fixture("erdos_problems.yaml")
        self.assertEqual(so.parse_erdos_yaml_block(y, "647")["status"], "verifiable")
        info = so.parse_erdos_yaml_block(y, "648")
        self.assertEqual((info["status"], info["status_date"], info["comments"]),
                         ("disproved (Lean)", "2026-09-03", "see forum"))
        self.assertIsNone(so.parse_erdos_yaml_block(y, "9999"))

    def test_arxiv_atom(self):
        e = so.parse_arxiv_atom(fixture("arxiv.xml"), so.parse_problem("WOWII 358"))
        self.assertEqual(len(e), 2)
        self.assertTrue(e[0]["exact"])
        self.assertEqual(e[0]["published"], "2026-10-02")
        self.assertFalse(e[1]["exact"])


def repo(name, kinds, lean_theorem=""):
    f = so.FileHit(name, "f", "u", kinds, "", "sorry-free" if lean_theorem else "", lean_theorem)
    return so.RepoFinding(name, kinds, [f])


class Verdicts(unittest.TestCase):
    ok = [so.SourceResult("arXiv", True, "no papers found")]

    def test_lean_beats_everything_but_curated(self):
        v, why = so.verdict(self.ok, [repo("a/b", ["proof"], "conjecture169"), repo("c/d", ["open"])])
        self.assertEqual(v, "LIKELY SOLVED (Lean found)")
        self.assertIn("still open", why)

    def test_curated(self):
        src = self.ok + [so.SourceResult("teorth/erdosproblems", True, "status proved", "solved")]
        self.assertEqual(so.verdict(src, [])[0], "SOLVED (curated source)")

    def test_contested(self):
        self.assertEqual(so.verdict(self.ok, [repo("a/b", ["disproof"]), repo("c/d", ["open"])])[0], "CONTESTED")

    def test_hedged_claim_is_attempt(self):
        self.assertEqual(so.verdict(self.ok, [repo("a/b", ["proof", "partial"])])[0], "ATTEMPTS FOUND")

    def test_nothing(self):
        self.assertEqual(so.verdict(self.ok, [])[0], "NOTHING FOUND")
        down = [so.SourceResult("arXiv", False, "unreachable")]
        self.assertEqual(so.verdict(down, [])[0], "NOTHING FOUND (incomplete)")


if __name__ == "__main__":
    unittest.main()
