# Reaching a family of targets

Let $X$ be an infinite set of cells, $\mathcal F$ a family of finite subsets of $X$, $\sigma$ a Maker policy on $X$ and $m\ge 1$ an integer.

The policy **reaches $\mathcal F$ by Maker's $m$-th move** if it is fresh on all inputs and, for every reply list $\beta$ legal for the [play with $m$ Maker moves](finite-play-and-legal-reply-prefixes.md) starting from the empty position, there is an $A\in\mathcal F$ with $A\subseteq M_m$. The policy is fixed before the replies are quantified over. The target $A$ may depend on the replies.

## Depends on

- [Fresh Maker policies](fresh-maker-policies.md)
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md)

## Proof depends on

None.

## Expansion

Identify the exact passages in the cited books for the target-set objective and its infinite-board setting. Distinguish this fixed-policy predicate from existence of a winning strategy.

## Sources

- D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, *Positional Games*, Oberwolfach Seminars 44, Birkhäuser, 2014, for Maker's objective of claiming a whole target set (not read; unverified).
- J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Cambridge University Press, 2008, for target shapes on the infinite square lattice (not read; unverified).

The finite-horizon predicate for a specified policy and legal reply lists is defined here.
