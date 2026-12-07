# Zhi-Wei Sun's "every n is a sum of …" conjectures (OEIS): computer searches (still open)

Each conjecture says that **every** natural number (or every `n > 1`) has a representation of a given shape.
One counterexample would disprove it, and a Lean proof that a specific `n` has no representation is a finite check.
So we searched every `n ≤ 10⁹` for a number with **no** representation. Statements follow DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/OEIS), where all are tagged `research open`.

| OEIS | Conjecture | Searched | Counterexamples |
|---|---|---|---|
| [A262824](https://oeis.org/A262824) (i) | `n = w² + x³ + 2y³ + m·z³` for each `m ∈ {3,4,5,6}` | all `n ≤ 10⁹` | none |
| A262824 (ii) | `n = w² + x³ + 2y³ + z⁴`, `… + 3z⁴`, `… + 6z⁴`, and `2w² + x³ + 4y³ + z⁴` | all `n ≤ 10⁹` | none |
| [A262880](https://oeis.org/A262880) (i) | `n = T(w) + x³ + b·y³ + c·z³` (`w > 0`) for the 18 listed pairs `(b,c)` | all `1 ≤ n ≤ 10⁹` | none |
| A262880 (ii) | `n = T(w) + 2x³ + b·y³ + c·z³` for `(b,c) ∈ {(3,4),(3,6),(4,8)}` | all `n ≤ 10⁹` | none |
| [A303656](https://oeis.org/A303656) | `n = a² + b² + 3^c + 5^d` for `n > 1` | all `n ≤ 10⁹` | none |
| [A308734](https://oeis.org/A308734) | `n = (2^a 3^b)² + (2^c 5^d)² + x² + y²` for `n > 1` | all `n ≤ 10⁹` | none |
| [A281976](https://oeis.org/A281976) | `n = x² + y² + z² + w²` with `x` and `x + 24y` both squares | all `n ≤ 10⁹` | none |

`T(w) = w(w+1)/2`. All variables are nonnegative integers unless stated.

These results are evidence, not proofs. Sun usually checked his conjectures to 10⁷–10¹⁰, so this mainly extends or confirms
the published ranges. The conjectures stay open.

## Method
* `cubes.c`: builds a bitset of every value of the cubic/quartic part up to `N`, then for each `n` tries every square
  (or triangular) number below it. `runall.sh` runs all the A262824/A262880 cases.
* `squares.c`: builds a bitset of all sums of two squares up to `N`, then for each `n` loops over the sparse remaining terms
  (powers of 3 and 5, smooth squares, or `a⁴` with `a² + 24y` square).

Sanity check: on a form that is not universal, such as `w² + 5x³ + 7y³ + 9z³` (`./cubes 1000 0 1 5 7 9 3`), the program immediately reports `n = 2, 3, 19, …`.
(Do not pass a coefficient of 0 to `cubes`; its loops assume positive coefficients.)
