# Verification notes

**The Longest Arithmetic Progression in a Complex Product Set**

Theorem 1.1 has a written proof. The Lean project proves six finite inequalities used in that proof. Each statement is exact for every finite input satisfying its hypotheses. The accompanying Python calculations test examples and constants.

## What Lean proves

| Paper | Lean declaration in namespace `Progression` | Content |
| --- | --- | --- |
| Proposition 3.1 | `complex_interval_bound` | A lower bound for the size of any complex set whose pairwise products cover the positive integers through M. |
| Lemma 4.1 | `row_max_bound` | In a nonnegative real matrix with common column sum H, the sum of the row maxima is at most H times the rank. |
| Section 5.1 | `finite_row_tail` | A bound for the sum outside the largest h entries of one row, assuming the required spacing. |
| Lemma 6.1 | `sparse_rank_bound` | A lower bound for rank in terms of row supports meeting pairwise in at most one column and weights with column sums at most one. |
| Equation (33) | `weighted_rank_bound` | The weighted inequality with an error term involving the sum of the squares of the weights. |
| Equation (39) | `local_discriminant_bound` | The finite comparison of grouped squares with the ordered-pair discriminant expression, given the valuation inequalities and content identity. |

The file `results/axioms.txt` shows the interval and triple conditions, the six checked bounds and their assumptions. Open `lean/Audit.lean` for the exact list of declarations audited.

**Proposition 3.1.** Take any subset P of the primes at most M. Write m for its size and T for the number of three-element subsets of P with product at most M. If C covers the interval, Lean proves

```text
(π(M) − m) m + T ≤ |C| m.
```

Choose the first m primes and divide by m for the statement on paper. The formal statement allows zero in C. A positive target necessarily uses two nonzero factors.

The formal proof uses the divisibility of the additive group of rationals to extend each prime valuation from rational units to complex units. The paper can restrict to the finitely generated group of factors. The formal proof uses an odd scalar chosen from the support of each coordinate vector in place of the generic evaluation in the paper. It counts independent coordinates for the large primes and the squarefree cubic coefficients in one linear map.

**Lemma 4.1.** The normalized inequality is [Riazanov and Vyalyi, Theorem 4.3](https://arxiv.org/pdf/1704.06507v1). The variable `w j i` is entry i of column j. Lean uses the dimension of the column span and assumes a nonempty column set.

**Section 5.1.** The disjoint sets K and L are the retained and omitted indices. At each integer level e, indices with value greater than e must be separated by at least p^(e+1). The proof counts those indices in blocks of that length, subtracts the retained entries and sums over the levels. For h ≥ 1 the terms beyond level N − 1 vanish. The subtraction in the bound is in the natural numbers.

**Lemma 6.1.** Here `w i j` is entry j of row i. Lean uses the dimension of the row span. Its support predicate is an equivalence with a nonzero entry. An empty support contributes zero through natural-number subtraction. In `RowScore.lean` the parameter b is 1/y − 2, so 1/(b + 1) is the paper's y/(1 − y). For equal weights and regular supports this formula agrees with [Tamo and Barg, Lemma 2.1](https://arxiv.org/pdf/1402.0916v1). The recurrence, the choice of a row of small loss and the rank induction are all proved in Lean.

**Equation (33).** The proof applies Lemma 6.1 with the smaller of x and 1/2, then bounds the cost of truncation by a multiple of x². It uses the support and rank of the actual input matrix.

**Equation (39).** For a fixed prime, assign each root its group label g and clipped weight a. Give omitted roots weight zero. Write eta for the negative part min(0, v) of a root valuation, u for the leading coefficient valuation and v(i,k) for the valuation of a root difference. Lean assumes the ultrametric lower bounds on v(i,k) and the identity u = −Σ eta. It checks the double sum including nonintegral roots. The right side is d + 2(d − 1)u + Σ v(i,k), with the sum over ordered distinct pairs. The proof on paper identifies the last two terms with the discriminant valuation.

## Running the checks

Use a Linux shell, Python 3.11 or later, Git, and [Elan](https://github.com/leanprover/elan) with Lake. Run the commands from the directory containing this file. The first three commands need only standard system tools and the Python standard library.

```sh
sha256sum -c SHA256SUMS
python3 verify_math.py
python3 check_quadratics.py
```

The Python tests take no input. Keep Python assertions enabled. The expected output is in `results/finite-checks.txt` and `results/quadratics.txt`. The tests include the opening example, the row recurrence at rational weights, the tail identity, cubic independence, the rounding argument and 315 signed interval examples through M = 1,000,000.

The second script checks the identity in Section 4.2 and tests 13 irreducible quadratic polynomials at three lengths. It reconstructs each pair of finite rows from the polynomial values and the valuation of the root separation. It stores twice the valuation as an integer. Only checks involving real logarithms use a floating-point tolerance. The tests exercise 3,393 columns, including cases with fractional valuations, nonintegral roots and repeated supports. For the last comparison the cutoff is p² > N, the condition used in the spacing argument.

```sh
cd lean
lake exe cache get
lake env bash verify.sh --replay
```

The first run can download the toolchain, dependencies and a large mathlib cache. Use the included manifest. The pinned versions are Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The reference run used cached dependencies at the pinned revisions.

The script builds the ten proof modules in a fresh temporary directory with compiler warnings treated as errors. It then compiles the audit, checks the reports for 17 public theorems and invokes `leanchecker` for the ten modules. Omitting `--replay` skips the last step. Reruns write logs to `lean/rerun/`. The logs supplied with the archive stay in `results/`. Replay checks the project's declarations relative to imported dependencies. It does not rebuild mathlib from source.

## Limits of the checks

The audit permits `propext`, `Classical.choice` and `Quot.sound`. The text and log checks are safeguards against an incomplete run. The actual formal evidence comes from Lean checking the proof terms.

The construction of the progression matrix and its rank bound, the valuation facts used in Sections 5 and 8, the archimedean estimates, the sieve, the passage to asymptotics, the integer basis count and the deduction of Theorem 1.1 all require mathematical review. The finite computations do not establish an asymptotic result. The proof on paper is self-contained apart from the mathematical results it invokes.
