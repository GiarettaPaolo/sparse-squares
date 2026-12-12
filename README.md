# Dense integer polynomials with fourth-root square support

[Paper](sparse.pdf) · [LaTeX source](sparse.tex) · [Lean theorem](lean/Sparse/FourProof.lean) · [Python verifier](verify.py)

For arbitrarily large degrees $n$, there is an integer polynomial $f$ with all $n+1$ coefficients nonzero and

$$
\left|\operatorname{supp}(f^2)\right| \le 74{,}000{,}000\,n^{1/4}.
$$

In fact, for every integer $t\ge 1000$ the construction gives such a polynomial with
$(210t)^4\le n\le(210t+1)^4$ and at most $74{,}000{,}000\cdot210t$ nonzero coefficients in its square.

Taking $t=352{,}381$ gives $210t>74{,}000{,}000$, so the square has **strictly fewer than $\sqrt n$ nonzero coefficients**. This answers the mathematical existence question in [Epoch AI’s FrontierMath problem](https://epoch.ai/frontiermath/open-problems/polynomial-square-few-coefficients). The proof chooses rational parameters by avoiding finitely many roots. The resulting coefficient array is too large to include as a JSON witness.

## Verify the proof in Lean

Install Git and [elan](https://github.com/leanprover/elan). The project pins Lean and Mathlib to v4.34.0. Starting at the repository root, run

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Verify.lean
lake env leanchecker --fresh --verbose Sparse.FromFourth
~~~

[Verify.lean](lean/Verify.lean) prints the statements and their axiom dependencies. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The last command replays the proof and its imports in a fresh kernel environment and can take several minutes.

| Result | Lean declaration |
| --- | --- |
| Degree interval and weight bound for each $t$ | [Sparse.Four.fourth_root_family](lean/Sparse/FourProof.lean) |
| Unbounded family with $\lvert\operatorname{supp}(f^2)\rvert^4\le74{,}000{,}000^4 n$ | [Sparse.fourth_root](lean/Sparse/FourProof.lean) |
| Equivalence of the support count and the direct coefficient test | [EpochAudit.faithful](lean/Sparse/Problem.lean) |
| Strict inequality with the real square root | [EpochAudit.fourth](lean/Sparse/FromFourth.lean) |
| Existence of a finite integer list satisfying the convolution test | [EpochAudit.fourthList](lean/Sparse/FromFourth.lean) |

## Run the Python verifier

From the repository root with Python 3.10 or later, run

~~~sh
python3 verify.py
~~~

The verifier uses the standard library. The first section checks the arithmetic on small examples, tests the paper’s square identity (8) at two points modulo different primes, and checks the fourth-root bound at $t=352{,}381$. Lean proves the general theorem.

### Reading the results

The parameter $t$ controls the size of the construction. Write $n$ for the degree of the polynomial and $w$ for the number of nonzero coefficients in its square. The second section compares an upper bound on $w$ with a lower bound on $\sqrt n$.

At $t=352{,}381$ the explicit count in Section 8 of the paper gives

$$
w\le 5{,}436{,}132{,}605{,}133{,}027
< 5{,}476{,}001{,}480{,}000{,}100\le \sqrt n.
$$

This guarantees the strict inequality by a margin of at least **39,868,874,867,073** without expanding the polynomial.

Run `python3 verify.py --details` for the degree interval, evaluation points and primes.

### Checking a coefficient array

To test a specific polynomial, run `python3 verify.py coefficients.json` or pipe an array to `python3 verify.py -`. Supply the nonzero integer coefficients in increasing degree order. The verifier computes the ordinary square by exact convolution and checks $w^2<n$, where $w$ counts its nonzero coefficients. It exits with 0 for a pass, 1 for a failed inequality, or 2 for invalid input. This mode takes quadratic time in the list length.

Run `python3 verify.py --help` to see the available commands.

## Rebuild the paper

Run `latexmk -pdf sparse.tex` from the repository root with a TeX Live installation that includes the New TX fonts.
