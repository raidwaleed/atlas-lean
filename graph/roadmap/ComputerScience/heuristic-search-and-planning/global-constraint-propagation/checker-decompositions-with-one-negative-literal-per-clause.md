# Checker decompositions with one negative literal per clause

Let $C_C$ be a [CNF decomposition](cnf-decomposition-of-a-propagator.md) of a consistency checker $f_C$, with input variables $\mathbf x$, auxiliary variables $\mathbf y$ and output variable $z$. Here a formula is a finite set of clauses, and a clause is a finite set of literals. Represent every domain by setting the variables of its removed literals to false and leaving the other variables of $\mathbf x$ unset. For the empty domain, all variables of $\mathbf x$ are then false. Let $Y \subseteq \mathbf y$ be the set of auxiliary variables that unit propagation on $C_C$ sets to true from the empty domain.

1. From no domain does unit propagation on $C_C$ set a variable of $Y$ to false, or a variable of $\mathbf y \setminus Y$ to true.
2. Exchange the literals $y$ and $\neg y$ in every clause of $C_C$, for each $y \in Y$, and keep only the clauses that then have exactly one negative literal. The result is a CNF decomposition of $f_C$ with the same $\mathbf x$, $\mathbf y$ and $z$.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: §4, p. 5, Lemma 3 with its proof for item 1, and Corollaries 2 and 3 with their proofs for item 2. Lemma 3 is stated for two domains from which $z$ becomes false; its proof does not use this. Corollary 3 is stated for all clauses; that only those with one negative literal are kept comes from its proof, which sets the others aside.
