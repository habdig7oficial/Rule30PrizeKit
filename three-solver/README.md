# Solver programs for the machine `Three`

Shared for the work that follows [#901](https://github.com/WolframInstitute/Rule30PrizeKit/pull/901) and [#906](https://github.com/WolframInstitute/Rule30PrizeKit/pull/906). This branch is only for sharing files. It is not meant to be merged.

**Status.** The solver results are computer searches, not Lean proofs. The theorem in `lean/MixedPeriods.lean` is proved in Lean, but it is a draft and not submitted. Everything was written with Claude Code, and no mathematician has checked it.

| File | What it does |
|---|---|
| `word_solver.py` | Asks CaDiCaL for a word that obeys the rules, in a window or on a whole circle. Can count the proof steps that are really used, or write the CNF file. |
| `forward.cpp` | Reads the center to the right cell by cell and drops a branch when a rule breaks. Uses all cores. |
| `small_facts.py` | Splits the solver proof into a chain of small facts of the form "this short pattern is impossible". |
| `lean/MixedPeriods.lean` | One theorem about periods with a large odd part, see below. |

Needed: Python 3 without packages, a C++17 compiler, and CaDiCaL. The copy that comes with Lean is found automatically if Lean was installed with elan. Otherwise set `CADICAL=/path/to/cadical`.

## The rules
`c` is the center, `two(t)` means `c(t)` and `c(t+1)` are both black, and `S_k(t)` is the xor of `two(t - 2^i)` for `i < k`. As in `Rule30PairEcho` and `settle`, for every level `k` from the power of two in the period on:

- **black:** if `c(t)` is black, then `S_k(t) = not c(t+1)`.
- **mono:** if `c(t)` and `c(t+1)` are white and `S_k(t) = 1`, then `S_k(t+1) xor c(t+2) = 1`.
- **wbw** (optional, the extra rule from ParkerGrootenhuis): if the center is white, black, white at `t, t+1, t+2`, then cell 1 is not black at both `t` and `t+2`. At a white tick, cell 1 is `S_k(t) xor c(t+1)`.

`wbw` follows from rule 30 at cell 1. If the center is white and cell 1 is black at `t`, then cell 1 is black at `t+1`. If the center is black at `t+1`, cell 1 is then white at `t+2`.

Windows use no period. A window that starts with `pair` begins with two black cells. This is enough, because a repeating center that is not white has such a pair.

## Periods divisible by 32 but not by 64 (levels 5 to 8)

| Command | Result |
|---|---|
| `word_solver.py window 5 8 150 300` | no word, 675,724 conflicts, 28 s |
| `word_solver.py window 5 8 0 300 pair trim` | no word, 226,072 proof steps used, 11 s |
| `word_solver.py window 5 8 0 300 pair wbw trim` | no word, **93,973 proof steps used**, 3 s |
| `word_solver.py window 5 8 0 237 pair wbw` | a word exists |
| `word_solver.py window 5 8 0 238 pair wbw` | no word |
| `forward 5 8 11 58 wbw` | every branch ends, last tick 236, 1,456,056,267 steps, 4 s on 11 cores |
| `small_facts.py 5 8 300 300 7 8000 55` | complete: 53 facts, 316,976 conflicts in all, largest 7,973 |
| `small_facts.py 5 8 300 300 7 8000 55 wbw` | complete: 51 facts, 295,613 conflicts in all, largest 7,871 |

`forward` counts every cell it tries, including the ones it rejects. The accepted cells are half of that, 728 million, which fits the number given in #901.

Without `wbw` the forward search is much longer. A run of 14 billion steps had done only 8% of the starting pieces.

## The case of #906, for comparison (levels 4 to 7)

| Command | Result |
|---|---|
| `word_solver.py window 4 7 20 90 pair trim` | no word, 1,592 proof steps used |
| `forward 4 7 11 20` | every branch ends, last tick 89, 296,384 steps |
| `forward 4 7 11 20 wbw` | every branch ends, last tick 65, 69,383 steps |
| `small_facts.py 4 7 150 150 5 3000 40` | complete: 10 facts, 8,154 conflicts in all |

So `wbw` should shorten the search for 32 as well, by about four times.

## Single periods
`word_solver.py circle A N wbw` looks at the period `2^A * N`. Up to 11 jobs ran at the same time, so the times are only a rough guide.

| Period | Command | Result |
|---|---|---|
| 80, 160, 224 | `circle 4 5`, `circle 5 5`, `circle 5 7` (without `wbw`) | no word, at most 3 s |
| 64, 128 | `circle 6 1 wbw`, `circle 7 1 wbw` | no word, 0 s |
| 192 | `circle 6 3 wbw` | no word, 46 s |
| 320 | `circle 6 5 wbw` | no word, 5 s |
| 448 | `circle 6 7 wbw` | no word, 31 s |
| 576 | `circle 6 9 wbw` | no word, 178 s |
| 704 | `circle 6 11 wbw` | no word, 7 s |
| 832 | `circle 6 13 wbw` | no word, 25 s (17 s without `wbw`) |
| 1472 | `circle 6 23 wbw` | no word, 88 s |
| 960, 1088, 1344, 1984 | `circle 6 N wbw` for `N = 15, 17, 21, 31` | **undecided** after 230 s |

`wbw` matters here: without it, 192 was undecided after 100 s with three seeds, and 448 and 576 after 600 s.

## Lean: periods with a large odd part
Machine `Three`, white left half, any right half. **`no_period_pow`:** let `p > 1` be odd, and let

- every number not divisible by `p` be plus or minus a power of two modulo `p`,
- none of `2^1, 2^2, …, 2^(2a)` be 1 modulo `p`,
- `e = 1`, or some power of two be 1 modulo `p` but not modulo `p^2`.

Then the center has no period `2^a * p^e` from some tick on, unless it is white at every tick.

| Period, every `e ≥ 1` | Excluded for |
|---|---|
| `2^a * 19^e` | `a ≤ 8` |
| `2^a * 47^e` | `a ≤ 11` |
| `2^a * 101^e` | `a ≤ 49` |
| `2^a * 103^e` | `a ≤ 25` |

This one theorem replaces the three in the first version of this file, and it contains `no_period` of #901. All four older statements are derived from it at the end of the file. After #906 only the cases with `a ≥ 5` are new.

**Idea.** The landing places of a pair fall into `q` classes, where `q` is the order of 2 modulo `p`. In each class one landing place hears an even number of far pairs (`quiet`, by a parity count on a square table, `triangle`), so it needs a pair at one of `2a + 1` near places. Two classes never share a place, so `q ≤ 2a` (`few_classes`).

`settle` is from #906 and is copied into the file with its helper lemmas, so that the file compiles with #901 alone. It shortens the proof a lot, because the rules can be used from level `a` on.

The file needs `Rule30PairEcho` from #901, which was not in `main` when this branch was made. To compile it, from a clone of this fork:

```
git fetch origin pair-echo three-solver
git checkout pair-echo
git show origin/three-solver:three-solver/lean/MixedPeriods.lean > lean/MixedPeriods.lean
cd lean && lake build Ruliology.CellularAutomata.Rule30PairEcho && lake env lean MixedPeriods.lean
```

In a fresh clone the first build is slow, well over 10 minutes on a laptop, because of `Rule30LeftAntiPeriod` in the kit. After that the file itself takes a few seconds. The axioms are propext, Classical.choice and Quot.sound.

A version inside the kit modules, with #901 and #906 together, also exists as a local draft. The kit's `Check.lean` passes for it.

## Checks
- **The solver and the forward search agree on the exact length.** The longest word that starts with a pair ends at cell 90 (levels 4 to 7), 66 (levels 4 to 7, `wbw`) and 237 (levels 5 to 8, `wbw`). One more cell makes it impossible, in both programs.
- **Every word that is found is checked again** from the definition of black and mono, outside the solver.
- **Controls that must have a word do have one:** the all-white center (`white`), and without mono (`nomono`) for example the repeating word `110000`, with levels 5 to 9 and 300 cells on each side.
- **Lean:** 19 damaged versions of the theorem and its examples (for example with a weaker condition) are rejected.
- The solver's own proofs were not replayed with a separate checker.

## Jobs that are too slow for a laptop
1. `word_solver.py circle 6 N wbw seconds=86400` for `N = 15, 17, 21, 31`. Different values of `seed=` can run side by side.
2. Periods divisible by 64 but not by 128: `word_solver.py window 6 9 0 R pair wbw seconds=86400` with `R` from 800 up. Without `wbw`, windows of up to 640 cells to the right still have words, and larger ones were undecided. With `wbw`, 640 and 800 were undecided after 50 s.

A word found in job 1 would be a whole circle that obeys these rules. It would be a candidate for a repeating center of `Three`, but the full machine would still have to be checked.

## Credit
The rules for the lowest level (`settle`) and the extra rule `wbw` are by ParkerGrootenhuis.
