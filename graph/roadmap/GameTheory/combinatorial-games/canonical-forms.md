# Canonical forms of short partizan games

[Short games](short-partizan-games.md) $G$, their Left and Right options, the relation $\ge$ and equality in value are understood as on the linked page: a short game is given by its finite sets of Left options and of Right options, which are short games again; the players Left and Right move in turn, a player who cannot move loses, and $G \ge H$ means that Left has a winning strategy in $G - H$ when Right makes the first move. Write $H \le G$ for $G \ge H$.

- A Left option $A$ of $G$ is *dominated* if $G$ has a Left option $B \ne A$ with $A \le B$. A Right option $A$ of $G$ is *dominated* if $G$ has a Right option $B \ne A$ with $B \le A$.
- A Left option $A$ of $G$ is *reversible* if $A$ has a Right option $A'$ with $A' \le G$. A Right option $A$ of $G$ is *reversible* if $A$ has a Left option $A'$ with $A' \ge G$.

Here $B \ne A$ means that $A$ and $B$ are different games; they may be equal in value. The *positions* of $G$ are $G$ itself and all games that can be reached from $G$ by finitely many moves of the two players in any order. A short game is *in canonical form* if none of its positions has a dominated or a reversible option.

For every short game $G$ there is exactly one short game in canonical form that is equal in value to $G$.

## Expansion

*Existence.* The value of $G$ does not change if one dominated option is removed. It does not change either if a reversible Left option $A$ is replaced by all Left options of one Right option $A' \le G$ of $A$, or a reversible Right option in the corresponding way; if $A'$ has no Left option, $A$ is just removed. In each case one shows that the player who moves second wins the difference of the old and the new game. Replacing an option by a game of the same value preserves the value of its parent. Thus the removal of a dominated option or the bypass of a reversible option at any position preserves the value of the whole game. Each such step strictly reduces the number of nodes of the unfolded game tree, so after finitely many steps a game in canonical form is reached.

*Uniqueness.* Let $G$ and $H$ be in canonical form and equal in value, and let $A$ be a Left option of $G$. If Left moves in $G - H$ to $A - H$, Right has a winning answer. It is not a move to $A' - H$ with a Right option $A'$ of $A$, because then $A' \le H$, hence $A' \le G$, and $A$ would be reversible. So it is a move to $A - B$ with a Left option $B$ of $H$, and $A \le B$. In the same way $B \le C$ for a Left option $C$ of $G$. As $A$ is not dominated, $C = A$, so $A$ and $B$ are equal in value, and by induction they are the same game. By symmetry $G$ and $H$ have the same Left options, and, by passing to the negatives, the same Right options. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Conway's book for the theorem on the simplest form of a short game and in Siegel's book for the fundamental theorem on canonical forms, compare the definitions of dominated and reversible options and the statement with them and give the places.

## Depends on

- [Sums and comparison of short partizan games](short-partizan-games.md)

## Proof depends on

- [Sums and comparison of short partizan games](short-partizan-games.md)

## Sources

- J. H. Conway, *On Numbers and Games*, London Mathematical Society Monographs 6, Academic Press, 1976 (not read; unverified).
- A. N. Siegel, *Combinatorial Game Theory*, Graduate Studies in Mathematics 146, American Mathematical Society, 2013 (not read; unverified).
