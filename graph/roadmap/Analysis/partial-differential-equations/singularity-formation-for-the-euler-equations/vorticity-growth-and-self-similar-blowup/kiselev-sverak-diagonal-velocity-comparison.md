# On the diagonal near the lowest boundary point the vertical velocity exceeds the horizontal one

Fix initial data $\omega_0$ in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md) with $0\le\omega_0\le1$ on $D^+$, $\|\omega_0\|_{L^\infty(D^\circ)}=1$ and $\omega_0=1$ on $D^+\cap\{x_1\ge\delta\}$. Let $0<\gamma\le\pi/4$, and let $\delta>0$ be small enough for the [sector velocity asymptotics at the lowest boundary point](kiselev-sverak-near-boundary-velocity-key-lemma.md) and for the [logarithmic lower bound](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md), with

$$
C_1\log\delta^{-1}>C(\gamma)
$$

for the constants $C_1$ and $C(\gamma)$ of these two pages. Then for every $t\ge0$ and every point $x=(r,r)\in D^+$ with $0<\sqrt2\,r<\delta$,

$$
u_2(x,t)-u_1(x,t)\;\ge\;2r\bigl(C_1\log\delta^{-1}-C(\gamma)\bigr)\;>\;0 .
$$

Moreover, every point $x=(s,x_2)\in D^+$ with $x_2\le s$ and $0<\sqrt2\,s<\delta$ has $u_1(x,t)\le -s\bigl(C_1\log\delta^{-1}-C(\gamma)\bigr)<0$.

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md), for $C(\gamma)$
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md), for $C_1$

## Proof depends on

- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)

## Expansion

- Source check: compare with (4.7) in the proof of Theorem 1.1 of the source below.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 4, proof of Theorem 1.1, (4.7), p. 1215, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9), as background. The statement in this form and its proof are derived here.
