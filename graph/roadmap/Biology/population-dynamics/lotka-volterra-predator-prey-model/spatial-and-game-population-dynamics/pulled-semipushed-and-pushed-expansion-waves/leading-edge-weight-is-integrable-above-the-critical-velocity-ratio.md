# The leading-edge fluctuation weight is integrable exactly above the critical velocity ratio

Let $D>0$ and $v\ge v_F>0$, and put

$$k = \frac{v}{2D}\left(1 + \sqrt{1 - v_F^2/v^2}\right).$$

Then the function $\zeta\mapsto e^{(2v/D - 3k)\zeta}$ is integrable on $(0,\infty)$ if and only if

$$\frac{v}{v_F}>\frac{3}{2\sqrt2}.$$

At $v/v_F=\tfrac{3}{2\sqrt2}$ the function is constant, so it is not integrable, although the [classification of expansion waves](classification-of-expansion-waves.md) counts this ratio as fully pushed.

## Depends on

- [Classification of expansion waves by the velocity ratio](classification-of-expansion-waves.md), for the threshold that the statement compares with

## Proof depends on

None.

## Expansion

The declaration `Biology.ExpansionWave.integrable_edgeWeight_iff` states this result. It remains to check it formula by formula at the strength of this page and then to link it.

## Remarks

The source's claims beyond the statement above. If the density decays at the leading edge as $e^{-k\zeta}$, where $\zeta=x-vt$ and $k$ is the rate above, then the integrands of the integrals that weight fluctuations by the squared front profile scale there as $e^{(2v/D-3k)\zeta}$. For such fronts these integrals stop converging at the leading edge when $v/v_F$ falls to $\tfrac{3}{2\sqrt2}$. The transition is universal: only the decay rate at the edge enters, so the threshold does not depend on the functional form of the growth rate $r(n)$.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), Eqs. 5–7 and the surrounding text. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
