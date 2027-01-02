# Bounded solutions of the first inner equation at a phase-field interface

Let $F(s)=\frac14(s^2-1)^2$, so that $F''(s)=3s^2-1$, let $q(z)=\tanh(z/\sqrt2)$ be the [interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), and let $c_0=\frac{2\sqrt2}3$. Then

$$
\int_{\mathbb R}q'\,dz=2,\qquad\int_{\mathbb R}(q')^2\,dz=c_0 .
$$

For real numbers $\mu$ and $\kappa$ the equation

$$
-w''+F''(q)\,w=\mu-\kappa\,q'
$$

has a bounded solution $w\in C^2(\mathbb R)$ if and only if $\mu=\dfrac{c_0}2\kappa$, and then the bounded solutions differ by multiples of $q'$.

## Depends on

- [Interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/interface-profile.md), for $q$

## Proof depends on

- [Linearization of the double-well equation at the optimal profile](linearization-at-the-optimal-profile.md), for the solvability condition
- [Derivative of the interface profile](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-deriv-at-interface-profile.md)
- [The interface profile tends to the tumour phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-top.md)
- [The interface profile tends to the host phase](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/tendsto-interface-profile-at-bot.md)
- [Integral of a derivative on an ordered interval](../../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the integral of $q'$
- [Value of the surface tension](../../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-tension-eq.md), for the integral of $(q')^2$
- [Change of variables in the Lebesgue integral on the line](../../../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md), for the substitution $s=q(z)$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement in this form and its proof are derived here.
