# Divergence theorem on a rectangle

Let $a\le b$ and $c\le d$ be real, $Q=[a,b]\times[c,d]$, and $f,g:\mathbb R^2\to E$ for a real normed space $E$. Assume $f,g$ are continuous on $Q$. Let $A_z,B_z:\mathbb R^2\to E$ be specified continuous real-linear maps at every $z$, equal to the Fréchet derivatives of $f,g$ respectively at interior points. If $z\mapsto A_z(1,0)+B_z(0,1)$ is Lebesgue integrable on $Q$, its integral is $\int_a^b g(x,d)\,dx-\int_a^b g(x,c)\,dx+\int_c^d f(b,y)\,dy-\int_c^d f(a,y)\,dy$. These are Bochner integrals (zero by convention in an incomplete target).

## Idea

The first coordinate contributes the difference between the vertical sides; the second contributes the difference between the horizontal sides. Opposite signs encode the outward direction.

## Statements

- [The outward flux equals the integral of the divergence](the-outward-flux-equals-the-integral-of-the-dive.md) (`MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`)

## In Mathlib

- [The box-integral divergence theorem in arbitrary finite dimension](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/BoxIntegral/DivergenceTheorem.lean#L269 "BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt") (`Analysis/BoxIntegral/DivergenceTheorem`)
