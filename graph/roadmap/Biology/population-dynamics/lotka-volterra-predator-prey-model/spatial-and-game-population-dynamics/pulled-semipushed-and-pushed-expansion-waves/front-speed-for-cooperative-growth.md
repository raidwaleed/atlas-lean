# Front speed for cooperative growth

Let $D,r_0,N>0$ and $B\ge0$, and consider the growth rate

$$r(n)=r_0\left(1-\frac nN\right)\left(1+B\,\frac nN\right).$$

The least speed $v$ of a front for this growth rate, in the sense of the page on the [Fisher velocity as a lower bound](invasion-fronts-are-at-least-as-fast-as-the-fisher-velocity.md), is

$$
v=2\sqrt{Dr_0}\ \text{ for }B\le2,\qquad v=\sqrt{\frac{Dr_0B}{2}}\left(1+\frac2B\right)\ \text{ for }B>2 .
$$

So expansions with cooperative growth are pulled for $B\le2$ and pushed with $v>v_F$ for $B>2$, in the [classification of expansion waves](classification-of-expansion-waves.md).

The same pulled-speed conclusion holds for $-1\le B<0$: there too the least speed is $v=2\sqrt{Dr_0}$.

## Depends on

- [Invasion fronts are at least as fast as the Fisher velocity](invasion-fronts-are-at-least-as-fast-as-the-fisher-velocity.md)
- [Classification of expansion waves by the velocity ratio](classification-of-expansion-waves.md)

## Proof depends on

- [Classes of the cooperative speed law](classes-of-the-cooperative-speed-law.md), for the last sentence

## Expansion

For $B>2$ the function $n=N/(1+e^{k\zeta})$ with $k=\sqrt{r_0B/(2D)}$ solves the front equation with the stated speed. What is left: that no slower front exists for $B>2$, that a front with the speed $v_F$ exists for $B\le2$, and the comparison with the source, which speaks of the speed of the expansion and not of the least speed of a front.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), Eq. 3 and the surrounding text. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
