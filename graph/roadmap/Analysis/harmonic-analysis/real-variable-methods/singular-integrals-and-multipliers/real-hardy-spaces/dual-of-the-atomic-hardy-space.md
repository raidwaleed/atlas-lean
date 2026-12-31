# The dual of the atomic Hardy space $H^1(\mathbb R^n)$ is $\mathrm{BMO}(\mathbb R^n)$ modulo constants

Let $n\ge1$. Functions on $\mathbb R^n$ are real valued and Lebesgue measurable here, and functions that agree almost everywhere are identified. A cube is a closed cube in $\mathbb R^n$ with sides parallel to the coordinate axes and with positive finite side length, and $|Q|$ is the Lebesgue measure of $Q$.

An **atom** is a function $a\in L^2(\mathbb R^n)$ for which there is a cube $Q$ with

$$
a=0\ \text{almost everywhere outside } Q,\qquad \int_{\mathbb R^n}a\,dx=0,\qquad \|a\|_2\le|Q|^{-1/2}.
$$

Then $\|a\|_1\le1$. The **atomic Hardy space** $H^1_{\mathrm{at}}(\mathbb R^n)$ is the space of the sums $f=\sum_{j\ge1}\lambda_ja_j$ with atoms $a_j$ and real numbers $\lambda_j$ such that $\sum_j|\lambda_j|<\infty$; the series converges in $L^1(\mathbb R^n)$. Its norm $\|f\|_{H^1_{\mathrm{at}}}$ is the infimum of $\sum_j|\lambda_j|$ over all such representations of $f$. Write $[b]_{\mathrm{BMO}}$ for the [mean-oscillation seminorm on cubes](../../bounded-mean-oscillation/bounded-mean-oscillation-on-cubes.md).

1. For each $b\in\mathrm{BMO}(\mathbb R^n)$ there is exactly one bounded linear functional $L_b$ on $H^1_{\mathrm{at}}(\mathbb R^n)$ with $L_b(a)=\int ab\,dx$ for every atom $a$; these integrals converge absolutely.
2. Every bounded linear functional on $H^1_{\mathrm{at}}(\mathbb R^n)$ is $L_b$ for some $b\in\mathrm{BMO}(\mathbb R^n)$.
3. For $b,b'\in\mathrm{BMO}(\mathbb R^n)$, $L_b=L_{b'}$ if and only if $b-b'$ is almost everywhere equal to a constant.
4. There is a constant $C$, depending only on $n$, with $[b]_{\mathrm{BMO}}\le\|L_b\|\le C\,[b]_{\mathrm{BMO}}$ for every $b\in\mathrm{BMO}(\mathbb R^n)$.

So $b\mapsto L_b$ induces a linear bijection, bounded in both directions, from $\mathrm{BMO}(\mathbb R^n)$ modulo constants onto the dual of $H^1_{\mathrm{at}}(\mathbb R^n)$.

## Remarks

The statement does not say that $fb$ is integrable for a general $f\in H^1_{\mathrm{at}}(\mathbb R^n)$.

It concerns the space defined by atoms. See [Fefferman's $H^1$–$\mathrm{BMO}$ inequality](../../bounded-mean-oscillation/exists-enorm-integral-mul-le-poisson-max.md) for a bound of $\int fb$, on the line and for bounded $f$ with compact support, by the $L^1$ norm of a maximal function of $f$.

## Expansion

The following proof is not part of the statement. Write $u_Q$ for the mean of $u$ over a cube $Q$. The bound $\|a\|_1\le1$ is the Cauchy–Schwarz inequality on $Q$. It gives $\|f\|_1\le\|f\|_{H^1_{\mathrm{at}}}$, so the infimum above, which is a seminorm, is a norm. If $f=\sum_j\lambda_ja_j$ as above, the partial sums converge to $f$ in $H^1_{\mathrm{at}}(\mathbb R^n)$, because the norm of $\sum_{j>J}\lambda_ja_j$ is at most $\sum_{j>J}|\lambda_j|$. Hence a bounded linear functional is determined by its values on atoms.

*Construction of $L_b$.* For every cube $Q$,

$$
\Bigl(\frac1{|Q|}\int_Q|b-b_Q|^2\,dx\Bigr)^{1/2}\le C\,[b]_{\mathrm{BMO}}
$$

with $C$ depending only on $n$. If $[b]_{\mathrm{BMO}}=0$, both sides are $0$. Otherwise take $\gamma=c_2/(2[b]_{\mathrm{BMO}})$ in the John–Nirenberg exponential bound with constants $c_1,c_2$: the mean of $e^{\gamma|b-b_Q|}$ over $Q$ is at most $1+c_1$, and $t^2\le2e^t$ for $t\ge0$ gives the estimate with $C=(8(1+c_1))^{1/2}/c_2$. So $b$ is square integrable on $Q$. For an atom $a$ with cube $Q$ the product $ab$ is integrable, and since $\int a=0$,

$$
\Bigl|\int ab\,dx\Bigr|=\Bigl|\int_Qa(b-b_Q)\,dx\Bigr|\le\|a\|_2\Bigl(\int_Q|b-b_Q|^2\,dx\Bigr)^{1/2}\le C\,[b]_{\mathrm{BMO}}.
$$

For an integer $N\ge1$ let $b_N=\max(-N,\min(b,N))$. Truncation does not increase distances, so for each cube $Q$ the mean of $|b_N-(b_N)_Q|$ over $Q$ is at most twice the mean of $|b_N-\max(-N,\min(b_Q,N))|$, hence at most $2[b]_{\mathrm{BMO}}$. Thus $|\int ab_N|\le2C[b]_{\mathrm{BMO}}$ for every atom $a$, and $\int ab_N\to\int ab$ as $N\to\infty$ by dominated convergence with the bound $|ab|$.

Now let $f=\sum_j\lambda_ja_j$ as above. Since $b_N$ is bounded and the series converges in $L^1$, $\int fb_N=\sum_j\lambda_j\int a_jb_N$. The terms are at most $2C[b]_{\mathrm{BMO}}|\lambda_j|$ in absolute value, so dominated convergence for series gives

$$
\lim_{N\to\infty}\int fb_N\,dx=\sum_j\lambda_j\int a_jb\,dx.
$$

The left side does not depend on the representation of $f$ and is linear in $f$. Call it $L_b(f)$. The right side is at most $C[b]_{\mathrm{BMO}}\sum_j|\lambda_j|$ in absolute value, so $\|L_b\|\le C[b]_{\mathrm{BMO}}$. This proves part 1 and the second inequality of part 4.

*Every functional is an $L_b$.* Let $L$ be a bounded linear functional. For a cube $Q$ let $L^2_0(Q)$ be the closed subspace of the functions in $L^2(\mathbb R^n)$ that vanish almost everywhere outside $Q$ and have integral $0$. A nonzero $g\in L^2_0(Q)$ is $|Q|^{1/2}\|g\|_2$ times an atom, so $|L(g)|\le\|L\|\,|Q|^{1/2}\|g\|_2$. By the Riesz representation theorem there is $h_Q\in L^2_0(Q)$ with

$$
L(g)=\int gh_Q\,dx\quad\text{for every } g\in L^2_0(Q),\qquad \|h_Q\|_2\le\|L\|\,|Q|^{1/2}.
$$

If $Q\subseteq Q'$, then $h_{Q'}-h_Q$ is orthogonal to $L^2_0(Q)$. Its restriction to $Q$ minus the mean over $Q$, extended by $0$, lies in $L^2_0(Q)$, so it is $0$: the function $h_{Q'}-h_Q$ is constant almost everywhere on $Q$. For $k\ge1$ let $Q_k=[-k,k]^n$ and let $b$ on $Q_k$ be $h_{Q_k}$ minus its mean over $Q_1$. These definitions agree on $Q_k\subseteq Q_{k+1}$, because there the two functions differ by a constant and both have mean $0$ over $Q_1$. This defines $b$ on $\mathbb R^n$, square integrable on every cube. A cube $Q$ lies in some $Q_k$, so $b-h_Q$ is constant almost everywhere on $Q$, and $b-b_Q=h_Q$ there because $h_Q$ has mean $0$. Hence

$$
\frac1{|Q|}\int_Q|b-b_Q|\,dx\le|Q|^{-1/2}\|h_Q\|_2\le\|L\|,
$$

so $b\in\mathrm{BMO}(\mathbb R^n)$ and $[b]_{\mathrm{BMO}}\le\|L\|$. For an atom $a$ with cube $Q$, $L(a)=\int ah_Q=\int ab$. So $L=L_b$, which is part 2.

*Uniqueness of $b$.* If $b-b'$ is constant almost everywhere, then $L_b$ and $L_{b'}$ agree on atoms. Conversely let $L_b=L_{b'}$ and $d=b-b'$. For a cube $Q$ the function $g$ equal to $d-d_Q$ on $Q$ and to $0$ elsewhere is in $L^2_0(Q)$, so it is a multiple of an atom and $\int gd=0$; hence $\int_Q|d-d_Q|^2=\int gd=0$. So $d$ is constant almost everywhere on every cube, hence on $\mathbb R^n$. This proves part 3. With part 3, the function found for $L=L_b$ differs from $b$ by a constant, which gives $[b]_{\mathrm{BMO}}\le\|L_b\|$.

- Source-check: look in the article of Coifman and Weiss for the duality of the atomic space $H^1$ and $\mathrm{BMO}$, compare the statement with it and give the place.

## Depends on

- [Bounded mean oscillation on cubes](../../bounded-mean-oscillation/bounded-mean-oscillation-on-cubes.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [John–Nirenberg exponential bound on cubes](../../bounded-mean-oscillation/john-nirenberg-exponential-bound-on-cubes.md)
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the case $p=q=2$, the Cauchy–Schwarz inequality.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): for $p=1$ the convergence of the series of atoms, for $p=2$ the Hilbert space $L^2_0(Q)$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for Lebesgue measure and for the counting measure on the indices $j$.

## Sources

- R. R. Coifman and G. Weiss, "Extensions of Hardy spaces and their use in analysis", Bull. Amer. Math. Soc. 83 (1977), 569–645 (not read; unverified).
- C. Fefferman and E. M. Stein, *$H^p$ spaces of several variables*, Acta Math. 129 (1972), 137–193 (not read; unverified).
