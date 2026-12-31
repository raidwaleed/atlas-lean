# Flow parameters from a coordinate hyperplane

Let $n\ge1$, let $M\subseteq\mathbb R^n$ be open, and let $f:\mathbb R^n\to\mathbb R^n$ be a map, of which only the values on $M$ matter. For $p\in M$ let $I_p$ be the set of the times $t$ for which some integral curve of $\dot x=f(x)$ in $M$, defined on an open interval that contains $0$ and $t$, starts at $p$ at time zero. For $t\in I_p$ let $\Phi(t,p)$ be the value at $t$ of one chosen curve of this kind; this is the [maximal flow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) of $f$ on $M$. For $z\in\mathbb R^{n-1}$ let $(0,z)\in\mathbb R^n$ be the point with first coordinate $0$ and remaining coordinates $z$. The map from flow parameters to points is

$$
\Psi(t,z)=\begin{cases}\Phi(t,(0,z))&\text{if }(0,z)\in M\text{ and }t\in I_{(0,z)},\\(0,z)&\text{otherwise.}\end{cases}
$$

The first parameter is elapsed time, and the remaining parameters specify the initial point on the coordinate hyperplane. The value in the second case is a convention.

The pairs $(t,z)$ of the first case form the [parameter domain](parameter-domain-of-the-flow-from-a-hyperplane.md).

## Remarks

If $f$ is continuously differentiable on $M$, the choice of the curve does not matter: for $t\in I_{(0,z)}$, all curves of this kind that start at $(0,z)$ have the same value at $t$. This uniqueness is not part of the definition.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=201), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §6.2, pp. 189–190, (6.8)–(6.9) and the construction at the end of p. 190 in the proof of Lemma 6.2.
