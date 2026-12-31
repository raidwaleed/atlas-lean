# Legal Snaky strategy by the thirty-fifth Maker move

Maker and Breaker start from empty finite sets of cells of $\mathbb Z^2$. There exists a policy $\sigma(r,M,B)$, choosing a cell outside $M\cup B$ for **every** remaining-move count $r$ and all finite sets $M,B$, with the following property. In round $k$ (starting from zero), propose $\sigma(35-k,M_k,B_k)$ and add it to $M_k$; then add the proposed reply $\beta_k$ to $B_k$. For any infinite reply list with the first 34 replies unclaimed after their respective Maker moves, Maker's set after the 35th Maker move has cardinality 35, contains an image of $\{(0,0),(1,0),(2,0),(3,0),(3,1),(4,1)\}$ under a square symmetry and translation, and is disjoint from Breaker's set after 34 replies. At each complete round count $k<35$ the two sets are disjoint and Breaker's set has cardinality $k$. No legality is required of the reply after the last Maker move.

## Depends on

- [Fresh Maker policies](maker-policies-on-infinite-boards/fresh-maker-policies.md)
- [Finite play and legal reply prefixes](maker-policies-on-infinite-boards/finite-play-and-legal-reply-prefixes.md)
- [Reaching a family of targets](maker-policies-on-infinite-boards/reaching-a-family-of-targets.md), for the objective of claiming a Snaky placement

## Proof depends on

- [Legal Snaky strategy by the twenty-first Maker move](snaky-legal-strategy-twenty-one-moves.md): a fresh policy $\sigma$ whose play with 21 Maker moves reaches a Snaky placement against every reply list legal for it.
- [Shifting the count of remaining moves](maker-policies-on-infinite-boards/shifting-the-count-of-remaining-moves.md): the policy $\sigma^{+14}$ is fresh, and its play with 35 Maker moves has the same positions as the play of $\sigma$ with 21 Maker moves through 21 complete rounds, so a reply list legal for the first is legal for the second.
- [Disjointness and counts in legal play with a fresh policy](maker-policies-on-infinite-boards/legal-play-with-a-fresh-policy.md): Maker's sets increase, so the placement in Maker's set after 21 moves stays in it after 35; the disjointness and cardinality claims, with $m=35$.

## Expansion

A good expansion gives this theorem its own Lean proof. The [twenty-one-move theorem](snaky-legal-strategy-twenty-one-moves.md) remains to be stated with the [fresh policies](maker-policies-on-infinite-boards/fresh-maker-policies.md), [positions and legal reply lists](maker-policies-on-infinite-boards/finite-play-and-legal-reply-prefixes.md).

## Related topics

- [Recursive Snaky certificate data and row invariants](snaky-thirty-five-move-certificate.md): data for certified subgames, meant for a direct construction of a 35-move strategy. The deduction from the 21-move theorem does not use it.

## Sources

- The deduction from the [21-move theorem](snaky-legal-strategy-twenty-one-moves.md), through the policy $\sigma^{+14}$ and the two steps above, is derived here.
- OpenAI, work on the game Snaky (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
