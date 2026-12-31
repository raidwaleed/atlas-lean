# Return time to a transversal hypersurface

Let $k\ge1$ be an integer, let $M\subseteq\mathbb R^n$ be open and let $f:\mathbb R^n\to\mathbb R^n$ be a map. Let $D\subseteq\mathbb R\times\mathbb R^n$ be open and let $\Phi:D\to\mathbb R^n$ be of class $C^k$. Suppose that $\Phi$ is a local flow of $f$ on $M$ in the following sense: for every $y\in M$,

- the set $I_y=\{t\in\mathbb R:(t,y)\in D\}$ is an interval that contains $0$;
- $\Phi(0,y)=y$, and $\Phi(t,y)\in M$ for every $t\in I_y$;
- the curve $t\mapsto\Phi(t,y)$ solves $\dot u=f(u)$ on $I_y$.

Let $U\subseteq\mathbb R^n$ be open, let $S:U\to\mathbb R$ be of class $C^k$ and let $\Sigma=\{z\in U:S(z)=0\}$ be its zero set. Suppose that $\Sigma$ is transversal to $f$: $DS(z)[f(z)]\ne0$ for every $z\in\Sigma$.

Let $x\in M$ and $T\in I_x$ with $\Phi(T,x)\in\Sigma$. Then there are an open set $V\subseteq M$ containing $x$ and a $C^k$ function $\tau:V\to\mathbb R$ such that $\tau(x)=T$ and

$$
\tau(y)\in I_y,\qquad \Phi(\tau(y),y)\in\Sigma\qquad(y\in V).
$$

If moreover $\Phi(T,x)=x$, there is a $C^k$ map $P:V\to\mathbb R^n$ with $P(x)=x$ such that $P(y)\in\Sigma$ and $P(y)=\Phi(\tau(y),y)$ for every $y\in V\cap\Sigma$.

See [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) for the maximal flow of a vector field.

## Remarks

- The hypotheses on $\Phi$ hold when $f$ is of class $C^k$ on $M$, $\Phi$ is its maximal flow and $D$ is the set of the pairs $(t,y)$ with $y\in M$ such that the maximal solution starting at $y$ is defined at time $t$. This [flow domain is open](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/is-open-maximal-mflow-domain.md), and by [smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md) $\Phi$ is of class $C^k$ on it.
- Transversality implies $DS(z)\ne0$ for every $z\in\Sigma$. When $\Sigma$ is not empty, it is therefore a hypersurface of class $C^k$.
- The function $\tau$ is a choice of a time near $T$ at which the trajectory meets $\Sigma$. It is not necessarily the first positive time, and $T$ itself may be zero or negative.
- When $x\in\Sigma$ is a periodic point and $T$ is its period, the map $P_\Sigma(y)=\Phi(\tau(y),y)$ from $V\cap\Sigma$ to $\Sigma$ is called a local Poincaré map of the section $\Sigma$.

These remarks are not part of the formal statement.

## Proof sketch

The derivative of $t\mapsto S(\Phi(t,x))$ at $T$ is $DS(\Phi(T,x))[f(\Phi(T,x))]\ne0$, so the [implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) solves $S(\Phi(t,y))=0$ for $t=\tau(y)$ near $(T,x)$. When $\Phi(T,x)=x$, put $P(y)=\Phi(\tau(y),y)$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=208), AMS Graduate Studies in Mathematics 140, author's preliminary version, §6.4, p. 197, (6.23)–(6.25) and Lemma 6.9; §6.2, p. 188, standing hypotheses following (6.7).
