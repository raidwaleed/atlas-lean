# Hat-integral weights for the neutral diffusion stencil

Let $u,f:[0,1]\to\mathbb R$ be continuous, with $u$ twice continuously differentiable on $(0,1)$. Suppose that for the neutral Wright–Fisher generator $L_0$,

$$
-L_0u(x)=-\tfrac12 x(1-x)u''(x)=f(x)\qquad(0 < x < 1).
$$

For an integer $n\ge 2$ set $h=1/n$, $v_i=u(ih)$ for $0\le i\le n$ and $g(s)=s(n-s)$. Use the exact endpoint values $v_0=u(0)$ and $v_n=u(1)$. For $1\le i < n$ let

$$
b_i(s)=\max\{0,1-|s-i|\},\qquad K_i(s)=b_i(s)\frac{g(i)}{g(s)}\qquad(0 < s < n).
$$

The weights $K_i$ are nonnegative and integrable. Their values at $0$ and $n$ do not affect the integrals. The centered stencil is

$$
\frac{g(i)}2(2v_i-v_{i-1}-v_{i+1})=\int_0^n K_i(s)f(s/n)\,ds.
$$

The masses $m_i=\int_0^n K_i(s)\,ds$ satisfy

$$
m_i\ge 1\qquad(1\le i < n),\qquad \sum_{i=1}^{n-1}m_i\le n.
$$

In particular, for the neutral mean absorption time $T(x)=-2(x\log x+(1-x)\log(1-x))$, with natural logarithms and $0\log 0=0$, the stencil applied to $v_i=T(ih)$ equals $m_i$.

## Depends on

- [Backward generator of the Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md) with zero selection
- [Hat function of a mesh node](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/finite-element-method-in-one-dimension/hat.md) in the coordinate $s=nx$
- [Kimura–Ohta mean absorption time of a neutral allele](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of the logarithm on the positive half-line](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) and [continuity of $-t\log t$ at zero](../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/continuity-of-neg-mul-log.md)
- [The neutral mean absorption time solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-mean-absorption-time.md) and vanishes at [zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time-zero.md) and [one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/mean-absorption-time-one.md)

## Sources

The integral formula and mass estimates are derived here. The generator and time conventions are those of `MathlibExt.Biology.PopulationGenetics.Diffusion.generator` and `MathlibExt.Biology.PopulationGenetics.Diffusion.meanAbsorptionTime`. Mean absorption time: Kimura and Ohta (not read; unverified).
