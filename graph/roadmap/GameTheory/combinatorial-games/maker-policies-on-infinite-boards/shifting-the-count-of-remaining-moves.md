# Shifting the count of remaining moves

Let $X$ be an infinite board, let $\sigma$ be a [Maker policy](fresh-maker-policies.md) on $X$ and let $d\ge 0$ be an integer. The *shift of $\sigma$ by $d$* is the Maker policy

$$\sigma^{+d}(r,M,B)=\sigma(\max(r-d,0),M,B),$$

so that $\sigma^{+d}(r,M,B)=\sigma(0,M,B)$ when $r\le d$. Then:

- If $\sigma$ is fresh, so is $\sigma^{+d}$.
- Fix an integer $n\ge 1$ and any reply list $\beta$. Write $M_k,B_k$ for the positions of the [play](finite-play-and-legal-reply-prefixes.md) of $\sigma$ with $n$ Maker moves and $M'_k,B'_k$ for those of the play of $\sigma^{+d}$ with $n+d$ Maker moves against the same $\beta$. Then $M'_k=M_k$ and $B'_k=B_k$ for every $0\le k\le n$.
- Consequently, if $\beta$ is legal for the play of $\sigma^{+d}$ with $n+d$ Maker moves, it is legal for the play of $\sigma$ with $n$ Maker moves, and Maker's set after the $n$-th Maker move is the same in both plays.

## Depends on

- [Fresh Maker policies](fresh-maker-policies.md)
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md)

## Proof depends on

- [Fresh Maker policies](fresh-maker-policies.md): every value of $\sigma^{+d}$ is a value of $\sigma$ at the same $M$ and $B$.
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md): in round $k<n$ the shifted play queries $\sigma^{+d}$ at the count $(n+d)-k$, and $\max((n+d)-k-d,0)=n-k$, so both plays make the same Maker move; induction on $k$.

## Expansion

A published source for this lemma remains to be found; until then its derivation is checked as an own result.

## Sources

- The shifted policy and the comparison of the two plays are derived here.
