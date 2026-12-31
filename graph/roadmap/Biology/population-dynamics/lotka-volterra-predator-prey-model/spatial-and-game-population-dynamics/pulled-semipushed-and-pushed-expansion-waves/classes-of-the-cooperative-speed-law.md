# Classes of the cooperative speed law

Let $D,r_0>0$, let $v_F=2\sqrt{Dr_0}$, and for $B\in\mathbb R$ put

$$
v(B)=\begin{cases}v_F,&B\le2,\\[1ex]\sqrt{\dfrac{Dr_0B}{2}}\left(1+\dfrac2B\right),&B>2.\end{cases}
$$

In the [classification of expansion waves](classification-of-expansion-waves.md), the wave with the data $D$, $r_0$ and $v(B)$ is pulled for $B\le2$, semipushed for $2<B<4$ and fully pushed for $B\ge4$.

The formula $v(B)$ is part of the hypotheses here. That it is the speed of the front for cooperative growth is the subject of the page on the [front speed for cooperative growth](front-speed-for-cooperative-growth.md).

## Depends on

- [Classification of expansion waves by the velocity ratio](classification-of-expansion-waves.md)

## Proof depends on

None.

## Expansion

The declaration `Biology.ExpansionWave.classify_cooperativeSpeed` states this result. It remains to check it formula by formula at the strength of this page and then to link it.

## Sources

- G. Birzu, O. Hallatschek and K. S. Korolev, "Fluctuations uncover a distinct class of traveling waves", *Proceedings of the National Academy of Sciences USA* (2018), Eqs. 3 and 7. <https://doi.org/10.1073/pnas.1715737115> (PMC5910819)
