# Layered monotone circuits for unit propagation with one negative literal per clause

Let $X$ and $V$ be disjoint finite sets of Boolean variables, and let $F$ be a [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md) over $X \cup V$, read as a finite set of $m$ clauses, each a finite set of literals. Suppose that exactly one literal of each clause of $F$ is negative, and that it is the negation of a variable of $V$.

For $A \subseteq X$, let $\alpha_A$ be the partial assignment that sets the variables of $A$ to false and leaves all other variables unset. Put $V_0(A) = \emptyset$ and, for $i \ge 1$, let $V_i(A)$ be the set of all $v \in V$ for which some clause of $F$ contains $\neg v$ and has all its positive literals in $A \cup V_{i-1}(A)$. These are the variables that $i$ breadth-first rounds of unit propagation set to false.

1. [Unit propagation](cnf-decomposition-of-a-propagator.md) on $F$ from $\alpha_A$, in any order, does not produce the empty clause. The variables that it sets are those of $V_{|V|}(A)$, all to false.
2. For every $k \ge 0$ there is a [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) that computes these sets for all $i \le k$. It has one input gate $b_x$ for each $x \in X$ and at most $2km + 1$ further gates: one AND gate without arguments, and $k$ layers, each with one OR gate for every clause of $F$ and one AND gate for every variable that occurs negated in $F$. For each $v \in V$ and each $i$ with $0 \le i \le k$, one of the further gates has this property for every $A \subseteq X$: on the input with $b_x = 0$ for $x \in A$ and $b_x = 1$ for $x \in X \setminus A$, its [value](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md) is $0$ exactly when $v \in V_i(A)$.

All $|V|$ rounds can be needed: for $V = \{y, z\}$ and the clauses $\neg y$ and $y \vee \neg z$, the variable $z$ becomes false only in the second round.

## Depends on

- [CNF formula](../../../Logic/propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)
- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md): unit propagation from a partial assignment, and when it produces the empty clause
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: proof of Lemma 4, §4, pp. 5–6, where $V$ consists of the auxiliary variables and the output variable. The source counts $|V| - 1$ layers, one for each auxiliary variable, and leaves out the gates whose arguments are not defined yet instead of using a constant.
