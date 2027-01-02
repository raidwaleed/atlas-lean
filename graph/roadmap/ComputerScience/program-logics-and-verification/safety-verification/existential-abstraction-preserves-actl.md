# ACTL* preservation under existential abstraction

Let $M = (S, I, \to, L)$ be a [Kripke structure](../../../Logic/temporal-logic/temporal-specification/kripke-structures-with-initial-states.md) with states $S$, initial states $I \subseteq S$, transition relation $\to$ and labelling $L$. Neither finiteness of $S$ nor totality of $\to$ is required. Let $A$ be a set of atomic propositions of $M$, and let $h : S \to \hat S$ be a surjection that respects them: $h(s) = h(t)$ implies $L(s) \cap A = L(t) \cap A$. The *existential abstraction* $\hat M$ has states $\hat S$, initial states $h(I)$, a transition $\hat s \to \hat t$ exactly when $s \to t$ in $M$ for some $s \in h^{-1}(\hat s)$ and $t \in h^{-1}(\hat t)$, and the labelling $\hat L(h(s)) = L(s) \cap A$.

The ACTL* formulas over $A$ are the state formulas built from true, false, the propositions in $A$ and their negations by conjunction, disjunction and the universal path quantifier, which is applied to path formulas built from state formulas by conjunction, disjunction, next, until and release. The quantifier ranges over the infinite paths that start at the state.

Let $\varphi$ be an ACTL* formula over $A$. If $\varphi$ is true in $\hat M$ at every state of $h(I)$, then $\varphi$ is true in $M$ at every state of $I$.

Predicate abstraction takes for $h$ the map that sends a state to the tuple of truth values of finitely many predicates, and for $\hat S$ the set of the tuples that occur. This is not part of the formal statement.

See [Simulation on the observed propositions by the existential abstraction](simulation-by-existential-abstraction.md) for the simulation of $M$, with each label $L(s)$ replaced by $L(s) \cap A$, by $\hat M$, and [Failure of transfer by an existential abstraction without label agreement](existential-abstraction-without-label-agreement.md) for an example in which $h$ does not respect $A$ and a formula does not transfer.

## Proof sketch

By [Simulation on the observed propositions by the existential abstraction](simulation-by-existential-abstraction.md), the pairs $(s, h(s))$ with $s \in S$ form a simulation of $M$, with each label $L(s)$ replaced by $L(s) \cap A$, by $\hat M$. They relate only equally labelled states, and $h$ maps $I$ into $h(I)$. The image under $h$ of an infinite path of $M$ is an infinite path of $\hat M$. By induction on ACTL* formulas, a formula over $A$ that is true at $h(s)$ in $\hat M$ is therefore true at $s$ in $M$.

The proof uses [Bisimulation preserves CTL* and simulation preserves ACTL*](../../../Logic/temporal-logic/temporal-specification/bisimulation-preserves-ctl-and-simulation.md).

## Sources

- E. Clarke, O. Grumberg, S. Jha, Y. Lu and H. Veith, "Counterexample-guided abstraction refinement", *CAV 2000*, LNCS 1855, Springer, 2000, Section 2 (existential abstraction and the respect condition) and Theorem 1, <http://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Conference%20Papers/Counterexample-guided%20Abstraction%20Refinement.pdf>
- E. M. Clarke, O. Grumberg and D. A. Peled, *Model Checking*, MIT Press, 1999
- J.-P. Katoen, *Model Checking*, Lecture 15: Bisimulation quotienting, RWTH Aachen University, 2019, "Simulation equivalence, ∀CTL* and ∀CTL", <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec15.pdf>
