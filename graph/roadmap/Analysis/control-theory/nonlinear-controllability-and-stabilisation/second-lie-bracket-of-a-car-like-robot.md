# Second Lie bracket for a car-like robot

Let $\ell\in\mathbb R$, let $g_1,g_2$ be the [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md) of a car-like robot with wheelbase $\ell$, and let $g_3=[g_1,g_2]$. For vector fields $X,Y$ on $\mathbb R^4$ let $[X,Y]\,(q)=DY(q)\,X(q)-DX(q)\,Y(q)$ be the [Lie bracket](iterated-lie-brackets.md). At every configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$ with $|\psi|<\pi/2$,

$$
[g_1,g_3]\,(q)=\frac1{\ell\cos^2\psi}\,(0,-\sin\varphi,\cos\varphi,0),
$$

where $1/(\ell\cos^2\psi)$ is read as $0$ when $\ell=0$.

See [Lie bracket of the drive and steering fields of a car-like robot](first-lie-bracket-of-a-car-like-robot.md) for $g_3$ and [Bracket determinant of a car-like robot](bracket-determinant-of-a-car-like-robot.md) for the four fields together.

## Remarks

The vector $(-\sin\varphi,\cos\varphi)$ in the plane is orthogonal to the heading direction $(\cos\varphi,\sin\varphi)$. So for $\ell\ne0$ this bracket points sideways. This is not part of the formal statement.

## Proof sketch

Where $|\psi|<\pi/2$, the field $g_3$ depends on $\psi$ only and $g_1$ has no $\psi$-component, so $Dg_3\,g_1=0$ and $[g_1,g_3]=-Dg_1\,g_3$. Since $g_3$ has only a heading component, this is $1/(\ell\cos^2\psi)$ times $\partial g_1/\partial\varphi=(0,-\sin\varphi,\cos\varphi,0)$.
