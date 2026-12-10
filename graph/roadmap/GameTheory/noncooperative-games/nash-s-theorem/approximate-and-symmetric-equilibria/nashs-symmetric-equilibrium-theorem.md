# Nash's symmetric equilibrium theorem

Let $X$ be a finite nonempty action set. Every [player-symmetric game](player-symmetric-game.md) with a finite player set $I$, common action set $X$ and real payoffs has a [symmetric mixed Nash equilibrium](symmetric-mixed-nash-equilibrium.md). Player symmetry means that the payoff functions satisfy $u_i(s\circ\pi)=u_{\pi(i)}(s)$ for every permutation $\pi$ of $I$, pure profile $s:I\to X$ and player $i\in I$.

There is a probability distribution $x$ on $X$ such that, when all players independently use $x$, no player can increase their expected payoff by changing only their own distribution. If $I$ is empty, any $x$ gives the empty equilibrium profile.

In particular, let $A$ be any real matrix indexed by $X\times X$ and set $B=A^\top$. The [symmetric bimatrix game](symmetric-bimatrix-game.md) $(A,B)$ on the same finite nonempty action set $X$ has a [symmetric Nash equilibrium](symmetric-bimatrix-nash-equilibrium.md) $(x,x)$ for some probability distribution $x$ on $X$.

## Proof sketch

For a nonempty player set, let every player but one play the same mixed strategy $x$. By symmetry the best-response set of the remaining player does not depend on which player it is, so $x \mapsto$ (best responses of one player against the others all playing $x$) is a correspondence on the single simplex of mixed strategies with nonempty convex values and closed graph. [Kakutani's fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md) gives an $x$ lying in its own image; then $x$ is a best response to the others' $x$ for every player, so the profile in which every player plays $x$ is a Nash equilibrium.

## Alternative proof sketch

For a nonempty player set, symmetry makes [Nash's improvement map](../exists-is-mixed-nash.md) commute with player permutations, so it maps the diagonal of identical mixed strategies into itself. Brouwer's fixed point theorem on that single simplex gives a symmetric fixed point, which is an equilibrium.

## Sources

- John Nash, "Non-Cooperative Games", Annals of Mathematics, 1951 (not read; unverified).
- John F. Nash, "Non-cooperative games", PhD thesis, Princeton University, 1950 (posted by Princeton University Library), §4, Theorem 4 (pp. 7–8).
- Christos H. Papadimitriou, "The Complexity of Finding Nash Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007 (not read; unverified).
