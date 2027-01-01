# Volume of a tetrahedron from its six edge lengths

Let $p_0,p_1,p_2,p_3\in\mathbb R^3$ be any four points, coplanar or not, and let $V$ be the Lebesgue measure of their convex hull. Let $a,b,c,d,e,f$ be real numbers whose squares are the squared distances of the pairs $p_0p_1$, $p_0p_2$, $p_0p_3$, $p_1p_2$, $p_1p_3$, $p_2p_3$, in this order; for example, the six edge lengths. Then

$$
\det\begin{pmatrix}
2a^2 & a^2+b^2-d^2 & a^2+c^2-e^2 \\
a^2+b^2-d^2 & 2b^2 & b^2+c^2-f^2 \\
a^2+c^2-e^2 & b^2+c^2-f^2 & 2c^2
\end{pmatrix}=288\,V^2 .
$$

## Remarks

This is the case $n=3$ of the [Cayley–Menger formula for the volume of a simplex](cayley-menger-volume-formula.md), after the row and the column of $p_0$ are subtracted from those of the other vertices.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, §41.6, proof of Theorem 34.5 (not read; unverified). The form with six edge lengths is derived here.
