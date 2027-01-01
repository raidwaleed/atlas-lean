# Sums and comparison of short partizan games

A *short game* is a pair $G = \{\mathcal{L} \mid \mathcal{R}\}$ of finite sets $\mathcal{L}$ and $\mathcal{R}$ of short games, the *Left options* and the *Right options* of $G$. This is a recursive definition: the game $0 = \{\emptyset \mid \emptyset\}$ comes first, and every short game is built in finitely many steps. Two players, Left and Right, play $G$ by moving in turn; Left moves to a Left option of the present game and Right to a Right option. A player who has to move and has no option loses. Every play ends after finitely many moves.

The *negative* $-G$ and the *sum* $G + H$ are defined recursively. The Left options of $-G$ are the negatives of the Right options of $G$, and its Right options are the negatives of the Left options of $G$. The Left options of $G + H$ are the games $G' + H$ for the Left options $G'$ of $G$ and the games $G + H'$ for the Left options $H'$ of $H$, and its Right options are formed in the same way from the Right options of $G$ and $H$. Write $G - H$ for $G + (-H)$.

Put $G \ge H$ if Left has a winning strategy in $G - H$ when Right makes the first move, and call $G$ and $H$ *equal in value* if $G \ge H$ and $H \ge G$.

Then $\ge$ is reflexive and transitive, so equality in value is an equivalence relation. If $G \ge H$, then $G + K \ge H + K$ for every short game $K$. With the sum and the relation $\ge$ the classes of short games that are equal in value form a partially ordered abelian group; its zero element is the class of $0$, and the inverse of the class of $G$ is the class of $-G$.

## Expansion

The sum is commutative and associative, $G + 0 = G$, $-(-G) = G$ and $-(G + H) = (-G) + (-H)$. In $G - G$ the player who moves second wins by answering every move with the corresponding move in the other summand; so $G \ge G$. If Left wins $A$ and $B$ moving second, Left also wins $A + B$ moving second, by answering in the summand in which Right has moved. The main step is a cancellation: if $A + Z \ge 0$ and $-Z \ge 0$, then $A \ge 0$. To see this, Left plays $A$ as the second player and follows the winning strategy in an imagined play of $A + Z$. Whenever this strategy tells Left to move in $Z$, Left lets Right answer in $Z$ by the strategy with which Right, moving second, wins $Z$, and asks the strategy for $A + Z$ again. After finitely many such steps the strategy tells Left to move in $A$. If $G \ge H$ and $H \ge K$, then $(G - K) + (H - H) = (G - H) + (H - K) \ge 0$, and the cancellation with $Z = H - H$ gives $G \ge K$. The remaining claims follow from $(G + K) - (H + K) = (G - H) + (K - K)$ and from the strategy for $G - G$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Conway's book for the definition of the order, the sum and the negative of games and for the theorem that they form a partially ordered group, compare the definition by winning strategies with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Sum of impartial games](sprague-grundy-theorem/game-sum.md)
- [Conway comparison on finite coin rows](../not-yet-classified/part-02/flipping-coins/game-le.md)

## Sources

- J. H. Conway, *On Numbers and Games*, London Mathematical Society Monographs 6, Academic Press, 1976 (not read; unverified).
- A. N. Siegel, *Combinatorial Game Theory*, Graduate Studies in Mathematics 146, American Mathematical Society, 2013 (not read; unverified).
