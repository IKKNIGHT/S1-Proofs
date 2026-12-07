# Is it still open?

Run this **before starting** on a problem and **again before publishing**. Round 1 lost most of its time to problems
that someone had already settled weeks earlier. This tool would have flagged all three of the round's test cases in under a minute.

```
python3 tools/still_open/still_open.py "WOWII 358" "Erdos 647" A262824
python3 tools/still_open/still_open.py --json "Graffiti 84" > card.json
```

It prints one status card per problem (see [examples/round1.md](examples/round1.md)). Exit code: `0` if nothing was found,
`1` if there are attempts only, `2` if some problem looks solved or contested, so you can use it as a gate in scripts.

## What it checks

| Source | How | What counts as a signal |
|---|---|---|
| GitHub code | 1–6 code-search spellings per ID (`"WOWII 358"`, `wowii358`, `graffiti358`, `GraphConjecture358`, `erdos_647`, …). Every hit is downloaded and re-checked locally, because GitHub's matching is loose. | Claim words (`counterexample`, `disproved`, `refuted`, `we prove`, `is true`, …) within 250 characters of the ID; hedges (`remains open`, `no counterexample up to`, `not a proof`, `reduction`, `step`); sorry-free Lean with a theorem **named** after the problem (`conjecture169`, `graphConjecture84`, `erdos_647`) |
| Dates | GitHub commit search for the ID in each top repo, falling back to the repo's created/pushed dates | first → last commit mentioning it |
| [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | raw file at `ErdosProblems/N.lean`, `OEIS/N.lean`, `WrittenOnTheWallII/GraphConjectureN.lean` | `@[category research open/solved]` on the main theorem |
| [teorth/erdosproblems](https://github.com/teorth/erdosproblems) | `data/problems.yaml` (Erdős IDs only) | `status` (proved / disproved / open …) and its date |
| arXiv | export API | papers naming the ID in title or abstract |
| Zenodo | records API | records naming the ID |
| OEIS | `oeis.org/search?q=id:A…&fmt=json` (OEIS IDs only) | comments that mention a proof or counterexample, last-edit date |

The Palomar registry has no public API we know of, so it isn't covered.

## Verdicts, in order of trust

1. 🟥 **SOLVED (curated source)**: teorth/erdosproblems or formal-conjectures says solved.
2. 🟥 **LIKELY SOLVED (Lean found)**: a sorry-free Lean theorem named after the problem exists somewhere.
   If another repo says the problem is still open, the card says so: often only a variant was proved.
3. 🟧 **LIKELY SOLVED**: unhedged proof/disproof language next to the ID.
4. 🟧 **CONTESTED**: claims exist, but other repos say it is still open.
5. 🟨 **ATTEMPTS FOUND**: people are working on it, with no claim detected.
6. 🟩 **NOTHING FOUND**, or ⬜ **NOTHING FOUND (incomplete)** when a source could not be reached.
   An unreachable source never counts as "nothing found".

This is a heuristic triage tool. Open the linked files before deciding anything.

## Round-1 check (2026-12-07)

| Problem | Known status | Card |
|---|---|---|
| WOWII 358 | disproved by anaxia-research/eCY (Oct 2026) | 🟧 LIKELY SOLVED, eCY first, dated 2026-10-09 |
| WOWII 169 | proved in Lean by several groups (Nov 2026) | 🟥 LIKELY SOLVED (Lean found), 4 repos with sorry-free `conjecture169` |
| WOWII 84 | proved in Lean by lightninnng/graffiti84 (Sep 2026) | 🟥 LIKELY SOLVED (Lean found), even though formal-conjectures still tags it `research open` |
| Erdős 647 | open; partial results only | 🟧 CONTESTED (partial Lean results, plus repos saying it is still open) |
| OEIS A262824 | open; we searched to 10⁹ | 🟨 ATTEMPTS FOUND |

## Requirements and notes

* Python 3.9+ standard library only. GitHub goes through `gh api` if the GitHub CLI is signed in, otherwise through
  `GITHUB_TOKEN` / `GH_TOKEN`. Code search allows 10 requests a minute, so the tool waits when it hits the limit.
  A typical problem takes 20–60 s cold.
* Responses are cached in `~/.cache/still-open` for 12 h (`--cache-hours`, `--no-cache`).
* Hits in this repo (`IKKNIGHT/S1-Proofs`) are ignored by default; change that with `--exclude-repo`.
* In the Claude cloud sandbox only GitHub is reachable; arXiv, Zenodo and OEIS show as ⚠️ unreachable there but work on a normal network.
* Tests (offline, fixtures only): `python3 -m unittest discover -s tools/still_open/tests`
