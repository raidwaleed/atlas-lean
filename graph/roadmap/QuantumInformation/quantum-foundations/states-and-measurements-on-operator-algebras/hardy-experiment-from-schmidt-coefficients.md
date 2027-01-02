# A Hardy experiment from the Schmidt coefficients of a two-qubit state

Let $s>t>0$ with $s^2+t^2=1$, let $e_1,e_2$ and $f_1,f_2$ be orthonormal bases of $\mathbb C^2$, and let $\psi=s\,e_1\otimes f_1+t\,e_2\otimes f_2$. Put

$$
a_1=\frac{\sqrt t\,e_1+\sqrt s\,e_2}{\sqrt{s+t}},\quad b_1=\frac{\sqrt t\,f_1-\sqrt s\,f_2}{\sqrt{s+t}},\quad
a_0=\frac{-t^{3/2}e_1+s^{3/2}e_2}{\sqrt{s^3+t^3}},\quad b_0=\frac{t^{3/2}f_1+s^{3/2}f_2}{\sqrt{s^3+t^3}} .
$$

These are unit vectors. For $x,y\in\{0,1\}$ let $E^x_1$ and $F^y_1$ be the orthogonal projections onto the lines of $a_x$ and $b_y$, and let $E^x_0=I-E^x_1$ and $F^y_0=I-F^y_1$. All eight projections have rank one. The behaviour $P(a,b\mid x,y)=\langle\psi,(E^x_a\otimes F^y_b)\psi\rangle$ satisfies [Hardy's conditions](hardy-conditions.md), and its Hardy probability is

$$
P(1,1\mid0,0)=\left(\frac{st\,(s-t)}{1-st}\right)^2>0 .
$$

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)
- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Proof depends on

None.

## Expansion

Compare the vectors and the probability with the cited article.

## Sources

- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified): background, for experiments on states with two different Schmidt coefficients.
- The statement in this form and its proof are derived here.
