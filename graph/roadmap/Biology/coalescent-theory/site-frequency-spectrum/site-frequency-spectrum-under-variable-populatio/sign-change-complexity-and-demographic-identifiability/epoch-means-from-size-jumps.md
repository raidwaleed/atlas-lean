# Mean coalescent epoch lengths from population-size jumps

Let $n\ge 2$ and $K\ge 1$ be integers. Fix a [piecewise-constant history](../piecewise-history.md) with rational start times $0=s_0<\cdots<s_{K-1}$ and positive real relative sizes $\nu_j$ on $[s_j,s_{j+1})$ for $0\le j<K$, where $s_K=\infty$. Write $\eta$ for the size function. The coalescent clock and its values at the finite breakpoints are

$$
R(t)=\int_0^t\frac{ds}{\eta(s)},\qquad
u_j=R(s_j)=\sum_{h=0}^{j-1}\frac{s_{h+1}-s_h}{\nu_h}\quad(0\le j<K).
$$

On a probability space let $X_2,\ldots,X_n$ be independent exponential random variables with respective rates $a_m=\binom{m}{2}$ for $2\le m\le n$. Put $S_k=\sum_{m=k}^n X_m$ and $S_{n+1}=0$. In the time-changed Kingman coalescent, $T_k$ is the length of the set of times $t\ge 0$ for which $S_{k+1}\le R(t)<S_k$.

For each integer $2\le k\le n$, $T_k$ is integrable and

$$
a_k\,\mathbb{E}[T_k]=\nu_0+
\sum_{j=1}^{K-1}(\nu_j-\nu_{j-1})
\sum_{m=k}^n e^{-a_m u_j}
\prod_{\substack{k\le \ell\le n\\ \ell\ne m}}
\frac{a_\ell}{a_\ell-a_m}.
$$

The sum over jumps is zero for $K=1$, and the product is one for $k=n$.

## Depends on

- [Piecewise-constant population-size history](../piecewise-history.md)
- [Size function of a piecewise-constant history](../size-fn.md)
- [Cumulative coalescence intensity](../cum-rate.md)
- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Clock and epoch lengths of the variable-size coalescent](../deterministic-coalescent-time-change.md)

## Proof depends on

- [Cumulative rate is affine on each piece](../cum-rate-piece.md), by induction on $j$, for $R(s_j)=u_j$, and for $R$ nondecreasing with $R(0)=0$, so that $R(t)\ge0$.
- [Occupancy probability of a phase](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-sum-le-lt-sum-eq-hypoexp-occupan.md), with $W_i=X_{n-i}$ for $0\le i\le n-k$ and the pairwise distinct rates $a_n,\ldots,a_k$, for $\Pr(S_{k+1}\le u<S_k)=\bigl(\prod_{\ell=k+1}^na_\ell\bigr)\sum_{m=k}^ne^{-a_mu}\big/\prod_{k\le\ell\le n,\,\ell\ne m}(a_\ell-a_m)$ at $u=R(t)\ge0$.
- [Survival-integral form of the first-coalescence quantity](../first-coal-mean-eq-integral.md), for $\int_{(0,\infty)}e^{-a_mR(t)}\,dt=c_m(\eta)$.
- [Closed form of the first-coalescence times](../choose-two-mul-first-coal-mean.md), for the convergence of these integrals and $a_mc_m(\eta)=\nu_0+\sum_{j=1}^{K-1}(\nu_j-\nu_{j-1})e^{-a_mR(s_j)}$.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), applied first to the nonnegative indicator of the event $\{(\omega,t):S_{k+1}(\omega)\le R(t)<S_k(\omega)\}$, which is measurable in $(\omega,t)$ as $S_k$, $S_{k+1}$ are measurable and $R$ is continuous (plain text; Mathlib, `measurableSet_lt`, `measurableSet_le`, `Continuous.measurable`, `measurable_fst`, `measurable_snd`): it gives $\mathbb E[T_k]$ in $[0,\infty]$ as the integral over $t$ of $\Pr(S_{k+1}\le R(t)<S_k)$. Integrating over $(0,\infty)$ or $[0,\infty)$ gives the same value, as $\{0\}$ is Lebesgue-null (plain text; Mathlib, `Real.volume_singleton`). The probability is a finite combination of the integrable functions $e^{-a_mR(t)}$, so this integral is finite and equals the real integral, computed term by term (plain text; Mathlib, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.integral_finsetSum`).
- [Evaluated Lagrange basis polynomial](../../../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md), at $t=0$ with the nodes $a_k,\ldots,a_n$, for the value $\prod_{\ell\ne m}a_\ell/(a_\ell-a_m)=w_m$ of the basis polynomial of $a_m$; the basis polynomials sum to the constant polynomial $1$, and evaluation commutes with finite sums (plain text; Mathlib, `Lagrange.sum_basis`, `Polynomial.eval_finsetSum`, `Polynomial.eval_one`).
- The rates $a_m=\binom m2$ are positive for $m\ge2$ and strictly increasing, as $a_{m+1}-a_m=m$, so the nodes are distinct and every $a_\ell-a_m$ with $\ell\ne m$ is nonzero; and $\prod_{\ell=k}^na_\ell=a_m\prod_{\ell\ne m}a_\ell$ isolates $a_m$ (plain text; Mathlib, `Nat.choose_two_right`, `Finset.mul_prod_erase`).
- [Multiplying a finite sum by a constant](../../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md), for multiplying the sum over $m$ by $a_k$ and by $\prod_{\ell>k}a_\ell$.

## Expansion

- Formalize the statement.

## Sources

- The clock and epoch conventions are those of [lineage counts and epoch lengths for piecewise-constant histories](../piecewise-constant-demography.md). The result is derived here.
