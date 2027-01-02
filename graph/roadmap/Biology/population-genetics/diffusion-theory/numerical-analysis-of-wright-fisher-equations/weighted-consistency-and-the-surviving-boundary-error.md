# Weighted consistency and the surviving boundary error

Let $L_0$ be the neutral Wright–Fisher generator. Let $u,f:[0,1]\to\mathbb R$ be continuous, with $u$ twice continuously differentiable on $(0,1)$ and

$$
-L_0u(x)=-\tfrac12 x(1-x)u''(x)=f(x)\qquad(0 < x < 1).
$$

For an integer $n\ge 2$, set $h=1/n$, $x_i=ih$ and $v_i=u(x_i)$ for $0\le i\le n$. Use the exact endpoint values. For $1\le i < n$ define the interior residual

$$
r_i=\frac{i(n-i)}2(2v_i-v_{i-1}-v_{i+1})-f(x_i).
$$

Write $M=\max_{[0,1]}|f|$ and $\omega_f(h)=\max\{|f(s)-f(t)|:s,t\in[0,1],\ |s-t|\le h\}$. Then

$$
\|r\|_{1,h}:=h\sum_{i=1}^{n-1}|r_i|\le \omega_f(h)+hM\longrightarrow 0
\qquad(n\to\infty).
$$

The two outermost residuals satisfy

$$
\lim_{n\to\infty}(r_1,r_{n-1})=(2\log 2-1)\bigl(f(0),f(1)\bigr),
$$

where $\log$ denotes the natural logarithm. In particular, for $f=1$ both residuals tend to $2\log 2-1$ rather than zero.

## Depends on

- [Backward generator of the Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md) with zero selection
- [Modulus of continuity](../../../../Analysis/real-functions/continuity-and-functional-equations/modulus-of-continuity/modulus-of-continuity.md)

## Proof depends on

- [Hat-integral weights for the neutral diffusion stencil](hat-integral-weights-for-the-neutral-diffusion-stencil.md)
- [The modulus of continuity bounds increments](../../../../Analysis/real-functions/continuity-and-functional-equations/modulus-of-continuity/le-modulus-of-continuity.md) and [tends to zero](../../../../Analysis/real-functions/continuity-and-functional-equations/modulus-of-continuity/modulus-of-continuity-tendsto-zero.md)
- [Dominated convergence along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) and [derivative of the logarithm on the positive half-line](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md)

## Sources

The residual bound and boundary limits are derived here. The generator and time conventions are those of `MathlibExt.Biology.PopulationGenetics.Diffusion.generator` and `MathlibExt.Biology.PopulationGenetics.Diffusion.meanAbsorptionTime`.
