# The standard map preserves area

For $K\in\mathbb R$ the *standard map* is

$$
S_K(p,\theta)=(p+K\sin\theta,\ \theta+p+K\sin\theta).
$$

It is read on one of three surfaces: the plane $\mathbb R^2$, the cylinder $\mathbb R\times(\mathbb R/2\pi\mathbb Z)$, where $\theta$ is taken modulo $2\pi$, or the torus $(\mathbb R/2\pi\mathbb Z)^2$, where $p$ and $\theta$ are both taken modulo $2\pi$. The area on each of them is the measure $dp\,d\theta$, the product of the length measures of the two coordinates.

**Theorem.** On each of the three surfaces $S_K$ is a well-defined $C^\infty$ diffeomorphism, with the inverse

$$
S_K^{-1}(p,\theta)=\bigl(p-K\sin(\theta-p),\ \theta-p\bigr).
$$

The determinant of its derivative in the coordinates $(p,\theta)$ is $1$ at every point. The map preserves area: for every Borel set $B$, the sets $B$ and $S_K(B)$ have the same area.

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Lebesgue measure on $\mathbb R^n$](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md), for the area on the plane

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

The fact is standard. The form given here and its proof are derived here; no further steps need pages.

## Sources

- The form given here and its proof are derived here.
