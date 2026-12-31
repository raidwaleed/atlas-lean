# A planar subharmonic function equals its punctured upper limit

Let $U\subseteq\mathbb C$ be open and $u:U\to\mathbb R\cup\{-\infty\}$ subharmonic. Then for each $p\in U$,

$$u(p)=\limsup_{\substack{z\to p\\z\in U,\ z\ne p}}u(z).$$

Here subharmonic means upper semicontinuous and subject to harmonic comparison on closed discs in $U$: a continuous real majorant on the boundary that is harmonic in the disc and continuous on its closure also majorizes $u$ in the interior. The limit superior excludes $p$. The equality rules out an isolated upward jump, not all discontinuities.

## Related topics

- [Comparison of subharmonic and harmonic functions](subharmonic-comparison-with-harmonic-functions.md): the comparison theorem there assumes finite continuous data. Here disc comparison is part of the extended-real definition; continuity at the point is not assumed.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=190), v1.10 (November 5, 2026), §7.4.1, Proposition 7.4.4, printed p. 190; the proof is posed as Exercise 7.4.5 on that page. For upper semicontinuity and the disc-comparison definition see [Definition 7.4.1, pp. 187–188](https://www.jirka.org/ca/ca.pdf#page=187). The constant-majorant argument is an independent verification.
