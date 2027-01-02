# Calderón–Zygmund operators map the atomic Hardy space $H^1(\mathbb R^n)$ boundedly into $L^1(\mathbb R^n)$

Let $n\ge1$ and let $\mathbb K$ be $\mathbb R$ or $\mathbb C$. Functions on $\mathbb R^n$ have values in $\mathbb K$ and are Lebesgue measurable, and functions that agree almost everywhere are identified. A cube is a closed cube in $\mathbb R^n$ with sides parallel to the coordinate axes and with positive finite side length, and $|Q|$ is the Lebesgue measure of $Q$.

An atom is a function $a\in L^2(\mathbb R^n)$ for which there is a cube $Q$ such that $a=0$ almost everywhere outside $Q$, $\int a\,dx=0$ and $\|a\|_2\le|Q|^{-1/2}$. Then $\|a\|_1\le1$. The atomic Hardy space $H^1_{\mathrm{at}}(\mathbb R^n)$ is the space of the sums $f=\sum_{j\ge1}\lambda_ja_j$ with atoms $a_j$ and $\lambda_j\in\mathbb K$ such that $\sum_j|\lambda_j|<\infty$; the series converges in $L^1(\mathbb R^n)$. Its norm $\|f\|_{H^1_{\mathrm{at}}}$ is the infimum of $\sum_j|\lambda_j|$ over all such representations of $f$.

Let $T$ be a bounded linear operator on $L^2(\mathbb R^n)$ with operator norm $\|T\|$, and let $k$ be a Borel measurable function on $\{(x,y)\in\mathbb R^n\times\mathbb R^n:x\ne y\}$ with values in $\mathbb K$. Suppose that:

- for every cube $Q$, every $f\in L^2(\mathbb R^n)$ that vanishes almost everywhere outside $Q$, and almost every $x\notin Q$, the function $y\mapsto k(x,y)f(y)$ is integrable on $Q$ and

    $$
    Tf(x)=\int_Qk(x,y)f(y)\,dy;
    $$

- there is a constant $A$ such that for all $y\ne y'$ in $\mathbb R^n$

    $$
    \int_{|x-y|\ge2|y-y'|}|k(x,y)-k(x,y')|\,dx\le A.
    $$

Then there is exactly one bounded linear operator $T_1\colon H^1_{\mathrm{at}}(\mathbb R^n)\to L^1(\mathbb R^n)$ with $T_1a=Ta$ for every atom $a$. It satisfies

$$
\|T_1f\|_1\le C\,(\|T\|+A)\,\|f\|_{H^1_{\mathrm{at}}}\quad\text{for } f\in H^1_{\mathrm{at}}(\mathbb R^n),
$$

where $C$ depends only on $n$, and $T_1f=Tf$ for every $f\in H^1_{\mathrm{at}}(\mathbb R^n)\cap L^2(\mathbb R^n)$.

## Remarks

The second condition on $k$ is Hörmander's condition. It holds, for a suitable $A$, if there are $\delta>0$ and $A'$ with $|k(x,y)-k(x,y')|\le A'|y-y'|^\delta|x-y|^{-n-\delta}$ whenever $|x-y|\ge2|y-y'|>0$, because the integral of $|z|^{-n-\delta}$ over $\{|z|\ge2h\}$ is a constant times $h^{-\delta}$ for $h>0$.

## Expansion

The following proof is not part of the statement. The bound $\|a\|_1\le1$ is the Cauchy–Schwarz inequality on $Q$. It gives $\|f\|_1\le\|f\|_{H^1_{\mathrm{at}}}$, so the infimum above, which is a seminorm, is a norm.

*Bound on atoms.* Let $a$ be an atom with cube $Q$ of centre $c$ and side length $\ell$, and let $B=\{x:|x-c|<\sqrt n\,\ell\}$. By the Cauchy–Schwarz inequality,

$$
\int_B|Ta|\,dx\le|B|^{1/2}\,\|T\|\,\|a\|_2\le(\omega_nn^{n/2})^{1/2}\,\|T\|,
$$

where $\omega_n$ is the volume of the unit ball. Every $y\in Q$ satisfies $|y-c|\le\sqrt n\,\ell/2$. So for almost every $x\notin B$ we have $x\notin Q$ and $|x-c|\ge2|y-c|$ for all $y\in Q$, and since $\int a=0$,

$$
Ta(x)=\int_Q\bigl(k(x,y)-k(x,c)\bigr)a(y)\,dy.
$$

By Tonelli's theorem and the second condition for the pairs $(c,y)$ with $y\ne c$,

$$
\int_{\mathbb R^n\setminus B}|Ta|\,dx\le\int_Q|a(y)|\int_{|x-c|\ge2|y-c|}|k(x,y)-k(x,c)|\,dx\,dy\le A\,\|a\|_1\le A.
$$

So $\|Ta\|_1\le M$ with $M=(\omega_nn^{n/2})^{1/2}\|T\|+A$. It remains to show that $\sum_j\lambda_jTa_j$ depends only on $\sum_j\lambda_ja_j$; the next step does this.

*Smoothing.* For $\varepsilon>0$ let $\varphi_\varepsilon=\varepsilon^{-n}\mathbf 1_{[-\varepsilon/2,\varepsilon/2]^n}$, so that $\|\varphi_\varepsilon\|_1=1$ and $\|\varphi_\varepsilon\|_2=\varepsilon^{-n/2}$. By Young's bound, $g\mapsto\varphi_\varepsilon*g$ is bounded from $L^1$ to $L^2$ with norm at most $\varepsilon^{-n/2}$, and from $L^2$ to $L^2$ with norm at most $1$. For $g\in L^2$, $\varphi_\varepsilon*g\to g$ in $L^2$ as $\varepsilon\to0$: for continuous $g$ with compact support the convergence is uniform and the supports stay in one compact set, and such $g$ are dense.

Let $a$ be an atom with cube $Q$ of side length $\ell$. Then $\varphi_\varepsilon*a$ has integral $0$, vanishes outside the cube with the centre of $Q$ and side length $\ell+\varepsilon$, and

$$
\|\varphi_\varepsilon*a\|_2\le\min(\ell^{-n/2},\varepsilon^{-n/2})\le2^{n/2}(\ell+\varepsilon)^{-n/2}.
$$

So it is $2^{n/2}$ times an atom, and $\|T(\varphi_\varepsilon*a)\|_1\le2^{n/2}M$. For $\varepsilon\le\ell$ the function $\varphi_\varepsilon*a-a$ has integral $0$ and vanishes almost everywhere outside the cube with the centre of $Q$ and side length $2\ell$, so it is $(2\ell)^{n/2}\|\varphi_\varepsilon*a-a\|_2$ times an atom, and

$$
\|T(\varphi_\varepsilon*a)-Ta\|_1\le M(2\ell)^{n/2}\,\|\varphi_\varepsilon*a-a\|_2\to0\quad(\varepsilon\to0).
$$

*The operator $T_1$.* Let $f=\sum_j\lambda_ja_j$ as above. The series converges in $L^1$, so $T(\varphi_\varepsilon*f)=\sum_j\lambda_jT(\varphi_\varepsilon*a_j)$ in $L^2$. By the bound just shown this series also converges in $L^1$, to the same function, since both kinds of convergence imply convergence in $L^1$ on each cube. Therefore

$$
\Bigl\|T(\varphi_\varepsilon*f)-\sum_j\lambda_jTa_j\Bigr\|_1\le\sum_j|\lambda_j|\,\|T(\varphi_\varepsilon*a_j)-Ta_j\|_1\to0\quad(\varepsilon\to0),
$$

by dominated convergence for series, as the terms are at most $(2^{n/2}+1)M|\lambda_j|$. So $\sum_j\lambda_jTa_j$ is the limit in $L^1$ of $T(\varphi_\varepsilon*f)$. It depends only on $f$ and is linear in $f$; call it $T_1f$. Then $T_1a=Ta$ for each atom $a$, and $\|T_1f\|_1\le M\sum_j|\lambda_j|$ for each representation of $f$, so $\|T_1f\|_1\le M\|f\|_{H^1_{\mathrm{at}}}$. This is the stated bound with $C=\max(1,(\omega_nn^{n/2})^{1/2})$. If also $f\in L^2$, then $T(\varphi_\varepsilon*f)\to Tf$ in $L^2$, so $T_1f=Tf$.

*Uniqueness.* The partial sums of $\sum_j\lambda_ja_j$ converge to $f$ in $H^1_{\mathrm{at}}(\mathbb R^n)$, because the norm of $\sum_{j>J}\lambda_ja_j$ is at most $\sum_{j>J}|\lambda_j|$. So a bounded linear operator on $H^1_{\mathrm{at}}(\mathbb R^n)$ is determined by its values on atoms.

- Source-check: look in Stein's book for the boundedness of singular integral operators from $H^1$ to $L^1$, compare the statement with it and give the place.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the case $p=q=2$, the Cauchy–Schwarz inequality.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the integral of $\varphi_\varepsilon*a$ is $0$.
- [Young’s convolution bound for an integrable kernel](../../../../potential-theory/harmonic-extension-to-a-half-space/young-lp-l1-convolution-bound.md): for $p=2$, applied to absolute values, with either $\varphi_\varepsilon$ or $|g|$ as the integrable function.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): for $p=2$.
- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): for $p=1$, the convergence of the series.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the counting measure on the indices $j$.

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press, 1993 (not read; unverified).
- R. R. Coifman and G. Weiss, "Extensions of Hardy spaces and their use in analysis", Bull. Amer. Math. Soc. 83 (1977), 569–645 (not read; unverified).
