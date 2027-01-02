# Order reversal mirrors the Horn formulas of the Halpern–Shoham logic

For a linear order $T$ let $T^{\mathrm{op}}$ be the same set with the reversed order, and for an interval $i=\langle x,y\rangle$ of $T$, $x\le y$, let $i^\circ=\langle y,x\rangle$, an interval of $T^{\mathrm{op}}$; so $i\mapsto i^\circ$ is a bijection between the intervals of $T$ and those of $T^{\mathrm{op}}$, and $i^{\circ\circ}=i$. On the [interval relation labels](relation.md) let $r\mapsto r^\circ$ be the involution that exchanges After with $\bar A$, Begins with Ends, $\bar B$ with $\bar E$, Later with $\bar L$ and Overlaps with $\bar O$, and fixes During and $\bar D$.

1. **Endpoint tests.** For every label $r$, every comparison mode and all intervals $i,j$ of $T$, the [endpoint test](holds.md) of $r$ holds of $(i,j)$ in $T$ if and only if the endpoint test of $r^\circ$ with the same mode holds of $(i^\circ,j^\circ)$ in $T^{\mathrm{op}}$.
2. **Formulas.** Let $\varphi^\circ$ be the [Horn formula](horn-fragments-of-the-halpern-shoham-logic.md) obtained from $\varphi$ by replacing every operator $\langle r\rangle$ by $\langle r^\circ\rangle$ and every $[r]$ by $[r^\circ]$. For a [semantics](semantics.md) $\mathsf s$ let $\mathsf s^\circ(r)=\mathsf s(r^\circ)$, and for a [valuation](valuation.md) $V$ on the intervals of $T$ let $V^\circ(p)=\{i^\circ: i\in V(p)\}$. Then $\varphi$ [holds](satisfies-at-2.md) at $i$ in $T$ under $\mathsf s$ and $V$ if and only if $\varphi^\circ$ holds at $i^\circ$ in $T^{\mathrm{op}}$ under $\mathsf s^\circ$ and $V^\circ$.
3. **Fragments.** $\varphi^{\circ\circ}=\varphi$, the map $\varphi\mapsto\varphi^\circ$ is primitive recursive on structural codes, and $\varphi^\circ$ has a box operator exactly when $\varphi$ has one; in particular it maps [the fragment](in-fragment-2.md) $\mathcal{HS}^\Diamond_{\mathit{horn}}$ to itself.

## Depends on

- [Horn fragments of the Halpern–Shoham logic](horn-fragments-of-the-halpern-shoham-logic.md)
- [Relation](relation.md)
- [Holds](holds.md), for the endpoint tests of the labels, among them the target condition of After and of its barred label
- [Semantics](semantics.md)
- [Valuation](valuation.md)
- [Satisfies At](satisfies-at-2.md)
- [In Fragment](in-fragment-2.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
