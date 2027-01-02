# A CNF decomposition of a propagator gives one of its induced checker

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). Let $f_P$ be a propagator and $C_P$ a CNF decomposition of $f_P$ whose clauses have at most three literals. Then a CNF decomposition
of the consistency checker induced by $f_P$, of size $O(|C_P|)$, can be computed from $C_P$ in polynomial time.

## Proof sketch

One argument goes as follows:

- the clauses of the checker decomposition: for each variable $p$ of $C_P$, two variables that record that unit propagation on $C_P$ sets $p$ true and that it
  sets $p$ false, with clauses that simulate the unit propagation of each clause of $C_P$ on them;
- unit propagation on these clauses never produces the empty clause and never forces a variable of $\mathbf x$, and it records the literals that unit
  propagation on $C_P$ derives;
- if no clause of $C_P$ is empty, the output variable is set to false exactly when unit propagation on $C_P$ produces the empty clause; an empty clause in $C_P$ is a case of its own.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Dual-rail clauses of a CNF formula](dual-rail-clauses-of-a-cnf-formula.md): the clauses of the checker decomposition, for $C_P$ with the direct-encoding clauses and the inputs $\mathbf x$
- [Unit propagation on the dual-rail clauses](unit-propagation-on-the-dual-rail-clauses.md)

## Remarks

The source's claims beyond the statement above.

- Any CNF formula can be converted into 3-CNF at a constant-factor cost in size without hindering unit propagation: Bessiere, Katsirelos, Narodytska and Walsh,
  footnote 2 to Theorem 1, p. 3.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Theorem 1, forward direction, with its proof and footnote 2 on 3-CNF, p. 3.
