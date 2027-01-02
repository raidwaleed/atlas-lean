# Decay rate of an invasion front at its leading edge

Let $n(x-vt)$ be a monotone front as on the page on the [Fisher velocity as a lower bound](invasion-fronts-are-at-least-as-fast-as-the-fisher-velocity.md), with $r(0)>0$, and let $v$ be the asymptotic speed at which such a front invades $n=0$. This page is for the claim that in the frame $\zeta=x-vt$ the density decays at the leading edge as $e^{-k\zeta}$ with

$$k = \frac{v}{2D}\left(1 + \sqrt{1 - v_F^2/v^2}\right),\qquad v_F=2\sqrt{D\,r(0)}.$$

It is not asserted here for every front. The number $k$ is the larger root of $Dk^2-vk+r(0)=0$, and a front that is faster than the asymptotic speed can decay at the smaller root.

## Depends on

- [Invasion fronts are at least as fast as the Fisher velocity](invasion-fronts-are-at-least-as-fast-as-the-fisher-velocity.md)

## Proof depends on

None.

## Expansion

Fix the hypotheses on $r$ for which the asymptotic speed is defined, for example as the least speed of a front. Say what decay as $e^{-k\zeta}$ means: at $v=v_F$ the two roots agree and the front may carry a factor that is linear in $\zeta$. Then state and prove the claim for $v>v_F$ and for $v=v_F$ separately, and compare the hypotheses with the source.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), the text after Eq. 6. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
