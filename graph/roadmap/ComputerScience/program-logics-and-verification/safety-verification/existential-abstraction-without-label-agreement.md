# Failure of transfer by an existential abstraction without label agreement

Let $M = (S, I, \to, L)$ be a [Kripke structure](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md) with states $S$, initial states $I \subseteq S$, transition relation $\to$ and labelling $L$. Let $A$ be a set of atomic propositions of $M$, let $p \in A$, and suppose that there are initial states $s, t \in I$ with $p \in L(s)$ and $p \notin L(t)$.

Let $\hat M$ be the existential abstraction of $M$ along the map from $S$ to a set $\{*\}$ with one element: its only state $*$ is initial, it has the transition $* \to *$ exactly when $M$ has a transition, and its label is $L(s_0) \cap A$ for the representative $s_0 \in S$ that the abstraction selects.

Then one of the two formulas $p$ and $\neg p$ is true in $\hat M$ at every initial state and false in $M$ at some initial state.

Both $p$ and $\neg p$ are ACTL* formulas over $A$. So the hypothesis of [ACTL* preservation under existential abstraction](existential-abstraction-preserves-actl.md) that states with the same image agree on the propositions in $A$ cannot be omitted.

## Proof sketch

If $p$ is in the label of $*$, then $p$ is true at $*$ and false at $t$. Otherwise $\neg p$ is true at $*$ and false at $s$. The argument works for every choice of $s_0$.

## Sources

- E. Clarke, O. Grumberg, S. Jha, Y. Lu and H. Veith, "Counterexample-guided abstraction refinement", *CAV 2000*, LNCS 1855, Springer, 2000, Section 2 (existential abstraction and the respect condition), <http://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Conference%20Papers/Counterexample-guided%20Abstraction%20Refinement.pdf>
