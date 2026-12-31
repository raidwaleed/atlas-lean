# Gödel's theorem on finite matrices for intuitionistic propositional logic

Consider formulas built from infinitely many propositional variables and $\bot$ with $\wedge$, $\vee$ and $\to$. A *matrix* for this language is a nonempty set $M$ of values with a subset $D \subseteq M$ of designated values, an element $\bot_M \in M$ and three functions $\wedge_M, \vee_M, \to_M \colon M \times M \to M$. A valuation $v$ in the matrix assigns an element of $M$ to every propositional variable, and it is extended to all formulas by $v(\bot) = \bot_M$ and $v(\varphi \mathbin{\circ} \psi) = v(\varphi) \circ_M v(\psi)$ for $\circ \in \{\wedge, \vee, \to\}$. A formula $\varphi$ is a *tautology* of the matrix if $v(\varphi) \in D$ for every valuation $v$.

There is no matrix with finitely many values whose tautologies are exactly the formulas that are derivable from the empty context in [natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md).

## Expansion

Suppose that a matrix with $n \ge 1$ values has all intuitionistic theorems among its tautologies. Take $n + 1$ different variables $p_0, \dots, p_n$ and let $\varphi_n$ be the disjunction of the formulas $(p_i \to p_j) \wedge (p_j \to p_i)$ for $0 \le i < j \le n$. Under every valuation, two of these variables, say $p_i$ and $p_j$ with $i < j$, have the same value. So $\varphi_n$ has the same value as the formula that results from it when $p_j$ is replaced by $p_i$, and this formula is an intuitionistic theorem, because one of its disjuncts is $(p_i \to p_i) \wedge (p_i \to p_i)$. Hence $\varphi_n$ is a tautology of the matrix. By the disjunction property, $\varphi_n$ is not an intuitionistic theorem, since none of its disjuncts is one. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gödel's note for the theorem that intuitionistic propositional logic has no realisation with finitely many truth values, compare the statement with it, in particular the definition of a realisation, and give the place.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Finite-valued logics and weak soundness](../../recognizing-problems-for-propositional-calculi/finite-valued-logics-and-weak-soundness.md)

## Proof depends on

- [Disjunction property of intuitionistic propositional logic](../disjunction-property-of-ipc.md)
- [Kripke soundness of intuitionistic propositional logic](../kripke-soundness-of-ipc.md)

## Sources

- K. Gödel, "Zum intuitionistischen Aussagenkalkül", *Anzeiger der Akademie der Wissenschaften in Wien* 69 (1932), 65–66 (not read; unverified).
- D. van Dalen, *Logic and Structure*, 4th ed., Springer, 2004 (not read; unverified).
