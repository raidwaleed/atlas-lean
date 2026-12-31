# Lie bracket of the drive and steering fields of a car-like robot

Let $\ell\in\mathbb R$, and let $g_1,g_2$ be the [drive and steering fields](drive-and-steering-fields-of-a-car-like-robot.md) of a car-like robot with wheelbase $\ell$. For vector fields $X,Y$ on $\mathbb R^4$ let $[X,Y]\,(q)=DY(q)\,X(q)-DX(q)\,Y(q)$ be the [Lie bracket](iterated-lie-brackets.md). At every configuration $q=(\varphi,x,y,\psi)\in\mathbb R^4$ with $|\psi|<\pi/2$,

$$
[g_1,g_2]\,(q)=\Big(-\frac1{\ell\cos^2\psi},0,0,0\Big),
$$

where $1/(\ell\cos^2\psi)$ is read as $0$ when $\ell=0$.

See [Second Lie bracket for a car-like robot](second-lie-bracket-of-a-car-like-robot.md) for the bracket of $g_1$ with this field.

## Proof sketch

The field $g_2$ is constant, and $g_1$ depends on $\psi$ only through its first entry $\tan\psi/\ell$. So $[g_1,g_2]=-Dg_1\,g_2=-\partial g_1/\partial\psi$.
