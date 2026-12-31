# Checker decompositions without negative input literals

Let $C_C$ be a [CNF decomposition](cnf-decomposition-of-a-propagator.md) of a consistency checker $f_C$, with input variables $\mathbf x$, auxiliary variables $\mathbf y$ and output variable $z$. Let $C_C^+$ be the formula that remains when every clause containing the negation of a variable of $\mathbf x$ is removed from $C_C$. Then $C_C^+$ is a CNF decomposition of $f_C$ as well, with the same $\mathbf x$, $\mathbf y$ and $z$.

Unit propagation even has the same result on the two formulas. Take any domain, and represent it by setting the variables of its removed literals to false and leaving the other variables of $\mathbf x$ unset. From there, unit propagation on $C_C$ and on $C_C^+$ sets the same variables, to the same values.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Lemma 2 of §4 with its proof, p. 5. The source compares the two formulas only at $z$. That all variables get the same values comes from the argument of that proof: the removed clauses never propagate.
