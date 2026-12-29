# Solver programs for the machine `Three`

Shared for the work that follows [#901](https://github.com/WolframInstitute/Rule30PrizeKit/pull/901) and [#906](https://github.com/WolframInstitute/Rule30PrizeKit/pull/906). This branch is only for sharing files. It is not meant to be merged.

**Status.** The solver results are computer searches, not Lean proofs. The three theorems in `lean/MixedPeriods.lean` are proved in Lean, but they are a draft: not submitted, and not yet run through the kit's `Check.lean`. Everything was written with Claude Code, and no mathematician has checked it.

| File | What it does |
|---|---|
| `word_solver.py` | Asks CaDiCaL for a word that obeys the rules, in a window or on a whole circle. Can count the proof steps that are really used, or write the CNF file. |
| `forward.cpp` | Reads the center to the right cell by cell and drops a branch when a rule breaks. Uses all cores. |
| `small_facts.py` | Splits the solver proof into a chain of small facts of the form "this short pattern is impossible". |
| `lean/MixedPeriods.lean` | Three theorems about periods with a large odd part, see below. |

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
Machine `Three`, white left half, any right half. The center has no period of these forms from some tick on, unless it is white at every tick. In all three `p` is odd.

| Theorem | Period | Condition on `p` | Example |
|---|---|---|---|
| `no_prime_power` | `2^a * p^e`, every `e ≥ 1` | every number not divisible by `p` is a power of two modulo `p^2`, and `p > 2a + 1` | `2^a * 19^e` for `a ≤ 8` |
| `no_signed` | `2^a * p` | every nonzero residue modulo `p` is plus or minus a power of two, and `p > 4a + 1` | `103 * 2^a` for `a ≤ 25` |
| `no_signed_power` | `2^a * p^e`, every `e ≥ 1` | as for `no_signed`, and `2^(p-1)` is 1 modulo `p` but not modulo `p^2` | `2^a * 47^e` for `a ≤ 11` |

After #906 only the cases with `a ≥ 5` are new.

The file needs `Rule30PairEcho` from #901, which was not in `main` when this branch was made. To compile it, from a clone of this fork:

```
git fetch origin pair-echo three-solver
git checkout pair-echo
git show origin/three-solver:three-solver/lean/MixedPeriods.lean > lean/MixedPeriods.lean
cd lean && lake build Ruliology.CellularAutomata.Rule30PairEcho && lake env lean MixedPeriods.lean
```

It compiled in about 10 s with #901 at `606aec4`. The axioms are propext, Classical.choice and Quot.sound.

Lemmas that may be useful for other cases:
- `free_next`: some black pair has no pair one tick later in any row (used for `no_prime_power`).
- `other_level`: a row that is disturbed at one level is not disturbed one round of the powers of two later (used for `no_signed`).
- `quiet`: some row is not disturbed at all, by a parity count (used for `no_signed_power`).
- `early`: the rules hold from level `a` on. This has the same content as `settle` in #906, which came first. It is proved again here only because #906 was not merged yet.

Still planned before submission: use `settle` instead of `early`, and state the theorems with shared lemmas, as asked in #901.

## Checks
- **The solver and the forward search agree on the exact length.** The longest word that starts with a pair ends at cell 90 (levels 4 to 7), 66 (levels 4 to 7, `wbw`) and 237 (levels 5 to 8, `wbw`). One more cell makes it impossible, in both programs.
- **Every word that is found is checked again** from the definition of black and mono, outside the solver.
- **Controls that must have a word do have one:** the all-white center (`white`), and without mono (`nomono`) for example the repeating word `110000`, with levels 5 to 9 and 300 cells on each side.
- **Lean:** 27 damaged versions of the three theorems (for example with a weaker condition) are rejected.
- The solver's own proofs were not replayed with a separate checker.

## Jobs that are too slow for a laptop
1. `word_solver.py circle 6 N wbw seconds=86400` for `N = 15, 17, 21, 31`. Different values of `seed=` can run side by side.
2. Periods divisible by 64 but not by 128: `word_solver.py window 6 9 0 R pair wbw seconds=86400` with `R` from 800 up. Without `wbw`, windows of up to 640 cells to the right still have words, and larger ones were undecided. With `wbw`, 640 and 800 were undecided after 50 s.

A word found in job 1 would be a whole circle that obeys these rules. It would be a candidate for a repeating center of `Three`, but the full machine would still have to be checked.

## Credit
The rules for the lowest level (`settle`) and the extra rule `wbw` are by ParkerGrootenhuis.
