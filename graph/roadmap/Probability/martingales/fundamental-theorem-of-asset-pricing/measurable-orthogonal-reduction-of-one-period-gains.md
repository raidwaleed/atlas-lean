# Measurable orthogonal reduction of one-period gains

On a probability space $(\Omega,\mathcal F,P)$ let $\mathcal G\subseteq\mathcal F$ be a sub-$\sigma$-field, $D\in\mathcal G$ and $R$ an $\mathcal F$-measurable vector in $\mathbb R^d$ with $d\ge1$. Suppose $z$ is a $\mathcal G$-measurable vector in $\mathbb R^d$ with $\|z\|=1$ and $z\cdot R=0$ almost surely on $D$. There is a $\mathcal G$-measurable orthogonal matrix $Q$ such that, writing $p$ for deletion of the first coordinate and $R'=\mathbf 1_D pQR$, one has almost surely

$$
\mathbf 1_D h\cdot R=(pQh)\cdot R'\qquad\text{for all }h\in\mathbb R^d.
$$

Every $\mathcal G$-measurable position $g$ in $\mathbb R^{d-1}$ lifts to $\mathbf 1_D Q^{\mathsf T}(0,g)$ with the same gain and with norm $\|g\|$ on $D$. In particular, if nonnegative gains of $\mathcal G$-measurable positions in $R$ must vanish almost surely, the same holds for $R'$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [A Householder reflection maps a vector to a multiple of the first unit vector](../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/householder-reflection-maps-a-vector-to-a-multiple-of-e1.md)
- [Measurable normalize](../../high-dimensional-probability/noiseless-gaussian-regression/measurable-normalize.md)
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)

## Expansion

Reflect $z$ onto a signed first basis vector, choosing the sign opposite to its first coordinate, with a fixed convention at zero. Use the identity outside the measurable set where $D$ holds and $z$ has norm one. The first coordinate of $QR$ then vanishes almost surely on $D$. The matrix depends on $z$ and $D$, not on the future return $R$.

## Sources

- The statement and argument are derived here.
