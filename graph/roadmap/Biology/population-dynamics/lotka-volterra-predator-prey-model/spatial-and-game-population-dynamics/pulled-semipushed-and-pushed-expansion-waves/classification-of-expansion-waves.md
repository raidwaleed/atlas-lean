# Classification of expansion waves by the velocity ratio

Let $D$, $r_0$ and $v$ be real numbers: a diffusion constant, a per-capita growth rate at zero density and the speed of an expansion. If $D>0$ and $r_0>0$, define the *Fisher (linear spreading) velocity*

$$v_F = 2\sqrt{D\, r_0}.$$

The expansion wave with these data is called

- *pulled* if $D>0$, $v>0$, $r_0>0$ and $v = v_F$;
- *semipushed* if $D>0$, $v>0$, $r_0>0$ and $1 < v/v_F < \tfrac{3}{2\sqrt 2} \approx 1.06$;
- *fully pushed* if $D>0$, $v>0$ and either $r_0>0$ and $v/v_F \ge \tfrac{3}{2\sqrt 2}$, or $r_0 < 0$ (strong Allee effect), where $v_F$ is undefined.

In all other cases it has no class: if $D\le0$ or $v\le0$, for $r_0=0$, and for $r_0>0$ and $v<v_F$.

**Setting.** The data come from a population of density $n(t, x)$ with carrying capacity $N$ that expands into empty habitat according to

$$\partial_t n = D\, \partial_x^2 n + r(n)\, n,$$

where the per-capita growth rate $r(n)$ satisfies $r(N) = 0$. Then $r_0=r(0)$, and $v$ is the asymptotic speed of the monotone front invading $n = 0$. The classification takes this speed as given.

## Depends on

None.

## Remarks

The source's claims beyond the statement above. The dynamics of pulled waves is driven by the low-density leading edge. In semipushed waves both bulk and edge contribute. The ratio $v/v_F$ measures how much growth in the bulk accelerates the front beyond the linearized edge prediction.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), Eqs. 1, 2 and 7 and the surrounding text. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
