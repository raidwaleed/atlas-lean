# Bracket determinant of a car-like robot

Let $\ell>0$, let $g_1,g_2$ be the [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md) of a car-like robot with wheelbase $\ell$, and let $g_3=[g_1,g_2]$ and $g_4=[g_1,g_3]$ be their first two [Lie brackets](iterated-lie-brackets.md), with $[X,Y]=DY\,X-DX\,Y$. At every configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$ with $|\psi|<\pi/2$, the matrix with the columns $g_1(q),g_2(q),g_3(q),g_4(q)$ in this order satisfies

$$
\det\big[g_1(q)\ \ g_2(q)\ \ g_3(q)\ \ g_4(q)\big]=\frac1{\ell^2\cos^4\psi}\ne0.
$$

See [Lie bracket of the drive and steering fields of a car-like robot](first-lie-bracket-of-a-car-like-robot.md) and [Second Lie bracket for a car-like robot](second-lie-bracket-of-a-car-like-robot.md) for $g_3$ and $g_4$, and [Lie algebra rank condition for a car-like robot](lie-algebra-rank-condition-for-a-car-like-robot.md) for the consequence.

## Proof sketch

In the $\psi$-row only $g_2$ has a nonzero entry. Expanding along this row leaves a $3\times3$ determinant with the columns $g_1,g_3,g_4$ without their last entry. In it only $g_1$ and $g_3$ have a heading entry, and expanding again gives $(\ell\cos^2\psi)^{-2}(\cos^2\varphi+\sin^2\varphi)$.
