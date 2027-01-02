# Vorticity trapping between moving vertical boundaries

Fix smooth initial data $\omega_0\in C^\infty(D)$ in the [disk setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md) that is odd in $x_1$ and satisfies $0\le\omega_0\le 1$ on $D^+$, $\|\omega_0\|_{L^\infty(D^\circ)}=1$, and $\omega_0=1$ on $D^+\cap\{x_1\ge\delta\}$ for a strip width $\delta>0$. Fix a sufficiently small $\gamma>0$ and choose $\delta>0$ sufficiently small for the [sector velocity asymptotics at the lowest boundary point](kiselev-sverak-near-boundary-velocity-key-lemma.md) and

$$
C_1\log\delta^{-1}>100C(\gamma),
$$

with $C_1$ as in the [logarithmic lower bound](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md) and $C(\gamma)$ as in the [sector velocity asymptotics at the lowest boundary point](kiselev-sverak-near-boundary-velocity-key-lemma.md).

For $0<s<1$, define the horizontal velocity envelopes

$$
\underline u_1(s,t)=
\min_{\substack{(s,x_2)\in D^+\\x_2<s}}u_1(s,x_2,t),
\qquad
\overline u_1(s,t)=
\max_{\substack{(s,x_2)\in D^+\\x_2<s}}u_1(s,x_2,t).
$$

For sufficiently small $0<\epsilon<\delta$, let $a,b$ be the moving bounds specified by

$$
\dot a(t)=\overline u_1(a(t),t),\quad a(0)=\epsilon^{10},
\qquad
\dot b(t)=\underline u_1(b(t),t),\quad b(0)=\epsilon.
$$

Assume in addition that $\omega_0=1$ on the [region below the diagonal](kiselev-sverak-region-below-the-diagonal.md) $\mathcal O(\epsilon^{10},\epsilon)$. On every time interval on which these envelopes and moving bounds are defined and $0<a(t)<b(t)<1$, the vorticity satisfies

$$
\omega(x,t)=1\qquad(x\in\mathcal O_t),
\qquad
\mathcal O_t=\mathcal O(a(t),b(t)).
$$

## Depends on

- [Odd-symmetric disk Euler setup](kiselev-sverak-odd-symmetric-disk-euler-setup.md)
- [Kiselev–Šverák region below the diagonal](kiselev-sverak-region-below-the-diagonal.md)
- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)

## Proof depends on

- [On the diagonal near the lowest boundary point the vertical velocity exceeds the horizontal one](kiselev-sverak-diagonal-velocity-comparison.md)
- [Sector velocity asymptotics at the lowest boundary point of odd-symmetric disk Euler flows](kiselev-sverak-near-boundary-velocity-key-lemma.md)
- [Logarithmic lower bound for the nonlocal vorticity integral](kiselev-sverak-logarithmic-nonlocal-integral-lower-bound.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md), for the trajectories of the flow

## Expansion

The comparison of the two velocity components on the diagonal, and the sign of $u_1$ below it, have a page of their own, listed first under Proof depends on. The trapping argument along the trajectories, with a Grönwall bound at the two vertical sides, needs no further page. It remains to compare the statement with the proof of Theorem 1.1 in the source.

## Sources

- A. Kiselev and V. Šverák, *Small scale creation for solutions of the incompressible two-dimensional Euler equation*, Ann. of Math. (2) 180(3) (2014), 1205–1220, Section 4, Proof of Theorem 1.1, velocity envelopes, moving-boundary equations, diagonal comparison, and the assertion that vorticity equals one on the moving region, [DOI:10.4007/annals.2014.180.3.9](https://doi.org/10.4007/annals.2014.180.3.9).
- Read in the published version (*Annals of Mathematics* 180 (2014), 1205–1220, the journal's PDF); step locators are its printed pages.
