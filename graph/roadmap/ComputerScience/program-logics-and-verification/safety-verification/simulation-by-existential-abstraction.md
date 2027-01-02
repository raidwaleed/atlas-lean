# Simulation on the observed propositions by the existential abstraction

Let $M = (S, I, \to, L)$ be a [Kripke structure](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md) with states $S$, initial states $I \subseteq S$, transition relation $\to$ and labelling $L$. Neither finiteness of $S$ nor totality of $\to$ is required. Let $A$ be a set of atomic propositions of $M$, and let $h : S \to \hat S$ be a surjection that respects them: $h(s) = h(t)$ implies $L(s) \cap A = L(t) \cap A$. The *existential abstraction* $\hat M$ has states $\hat S$, initial states $h(I)$, a transition $\hat s \to \hat t$ exactly when $s \to t$ in $M$ for some $s \in h^{-1}(\hat s)$ and $t \in h^{-1}(\hat t)$, and the labelling $\hat L(h(s)) = L(s) \cap A$.

The structure $\hat M$ simulates the restriction of $M$ to the labels $L(s) \cap A$, that is, the structure $M$ with each label $L(s)$ replaced by $L(s) \cap A$: the relation that relates $s \in S$ to $a \in \hat S$ exactly when $h(s) = a$ has the following properties.

1. If $s \in I$, then $h(s)$ is an initial state of $\hat M$.
2. If $h(s) = a$ and $s \to s'$ in $M$, then there is $a' \in \hat S$ with $a \to a'$ in $\hat M$ and $h(s') = a'$.
3. If $h(s) = a$, then $\hat L(a) = L(s) \cap A$.

See [ACTL* preservation under existential abstraction](existential-abstraction-preserves-actl.md) for the transfer of formulas from $\hat M$ to $M$, and [The graph of the abstraction map is a simulation into the existential abstraction](../../process-calculi/existential-abstraction-of-labelled-transition-s/is-simulation-exists-abs.md) for labelled transition systems.

## Sources

- E. Clarke, O. Grumberg, S. Jha, Y. Lu and H. Veith, "Counterexample-guided abstraction refinement", *CAV 2000*, LNCS 1855, Springer, 2000, Section 2 (existential abstraction and the respect condition), <http://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Conference%20Papers/Counterexample-guided%20Abstraction%20Refinement.pdf>
