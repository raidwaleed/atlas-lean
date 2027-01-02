# Strict catalysis and self-replicable siphons

Let $G$ be a [reaction network with real complexes](../../../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md), with a finite set $S$ of species and finitely many reactions $y_r \to y'_r$, whose complexes have nonnegative coordinates. A *reaction pathway* from $y$ to $y'$ is a finite sequence of steps $y_r + w \to y'_r + w$, possibly empty, that leads from $y$ to $y'$, where the reaction $r$ and the vector $w \ge 0$ may change from step to step. For $y, y' \in \mathbb{R}^S$ let $\min(y, y')$ be the componentwise minimum.

The network is *strictly catalytic* when there is a reaction pathway from some $y$ to some $y'$ such that, with $m = \min(y, y')$, for no real $k > 0$ there is a reaction pathway from $k(y - m)$ to $k(y' - m)$.

For a particular set $T \subseteq S$, call $T$ *catalytic* if some pathway from $y$ to $y'$ has $m = \min(y, y')$ with $\operatorname{supp} m = T$ and there is no pathway from $y - m$ to $y' - m$. Call $T$ *strictly catalytic* if one such witness excludes a pathway from $k(y - m)$ to $k(y' - m)$ for every real $k > 0$. A network is catalytic, respectively strictly catalytic, if some set has the corresponding property. The set in this definition need not be the siphon in item 1 below: that item gives containment in the support, not equality.

A set $T \subseteq S$ is a *siphon* when every reaction whose product complex has a nonzero coefficient at some species of $T$ has a reactant complex with a nonzero coefficient at some species of $T$. It is *self-replicable* when some reaction pathway from $y$ to $y'$ has $(y' - y)_i > 0$ for all $i \in T$, and *critical* when no nonzero vector $w \ge 0$ that is orthogonal to all reaction vectors $y'_r - y_r$ has its support in $T$.

1. If $T$ is a nonempty self-replicable siphon, then $G$ is strictly catalytic. More precisely, there is a reaction pathway from some $y$ to some $y'$ such that $m = \min(y, y')$ is positive at every species of $T$ and for no real $k > 0$ there is a reaction pathway from $k(y - m)$ to $k(y' - m)$.
2. If $G$ is [weakly reversible](../../../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/is-weakly-reversible.md) and has a nonempty critical siphon, then $G$ is strictly catalytic.

## Depends on

- [Real Exponent Network](../../../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/real-exponent-network.md)
- [Is Weakly Reversible](../../../../../../Dynamics/smooth-dynamics/reaction-networks-with-real-exponents/is-weakly-reversible.md)

## Proof depends on

- [Minimal critical siphons are drainable or self-replicable in networks with nonnegative complexes](minimal-critical-siphons-are-drainable-or-self-replicable.md): part 3.

## Proof sketch

1. Take a pathway from $u$ to $u'$ with $u' - u$ positive on $T$. Adding the vector that is $1$ at every species to all its states gives a pathway from $y$ to $y'$ with $y, y'$ positive everywhere and $y' - y$ positive on $T$. Then $m = \min(y, y')$ is positive, $y - m$ vanishes on $T$, and $y' - m$ is positive on $T$. A step $y_r + w \to y'_r + w$ that starts at a state vanishing on $T$ ends at a state vanishing on $T$: the reactant complex $y_r$ contains no species of $T$, hence neither does $y'_r$, because $T$ is a siphon. So no pathway leads from $k(y - m)$ to $k(y' - m)$.
2. In a weakly reversible network each reaction lies on a closed directed path of reactions. Adding up the reaction vectors along one such path for each reaction gives $0$, with a positive coefficient for every reaction, so $G$ is consistent. By part 3 of the theorem on minimal critical siphons, a critical set is then self-replicable, and 1 applies.

## Remarks

The pathway in 1 cannot always be chosen with $T$ as the exact support of $m$. For the single reaction $A + J \to 2A + J$ and the self-replicable siphon $T = \{A\}$, the amount of $J$ is positive and constant along every nonempty pathway, so $J$ belongs to the support of $m$; and an empty pathway has $y - m = y' - m$, which an empty pathway joins. This is not part of the statement.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Corollary 7.11 and Theorem 7.13.

## Related topics

- [Weakly reversible networks with critical siphons are catalytic](../catalysis-and-critical-siphons-in-reaction-networks/critical-siphons-imply-catalysis-in-weakly-reversible-networks.md): for integer complexes, with catalysis defined by one pathway between monomials.
