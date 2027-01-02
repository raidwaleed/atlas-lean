# Bounded quadratic Diophantine systems for recursively enumerable sets

Let $A\subseteq\mathbb N$ be a [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) set. There are constants $c,k\in\mathbb N$ and a computable map that sends each $u\in\mathbb N$, whose binary representation without leading zeros has $L$ digits ($L=1$ for $u=0$), to polynomials $q_1,\dots,q_r\in\mathbb Z[y_1,\dots,y_m]$ with $m\ge L$ and $r\le L+c$, each of degree at most $2$, with at most $k$ monomials and with coefficients of absolute value at most $k$, such that the system $q_1=\dots=q_r=0$ has a solution in $\mathbb Z_+^m$ exactly when $u\in A$, where $\mathbb Z_+=\mathbb N=\{0,1,2,\dots\}$. The map outputs each $q_i$ as the list of its nonzero coefficients with their exponent tuples.

## Depends on

- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md): a set recognizable by a multi-stack machine is recursively enumerable in the sense of the DPRM theorem.
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md): proved on main; a fixed polynomial $p\in\mathbb Z[x_0,t_1,\dots,t_h]$ with $h$ witness variables, $s$ nonzero monomials and coefficients of absolute value at most $a$, all depending only on $A$, with $u\in A$ exactly when $p(u,t)=0$ for some $t\in\mathbb N^h$.
- [A binary numeral as the solution of linear equations](a-binary-numeral-as-the-solution-of-linear-equations.md): $L$ linear equations in new variables $w_0,\dots,w_{L-1}$ forcing $w_{L-1}=u$.
- [Quadratic systems from one polynomial equation by product variables](quadratic-systems-from-one-polynomial-equation-by-product-variables.md): applied to $p(w_{L-1},t)$, a fixed number $N+1$ of equations of degree at most $2$, depending only on $p$.
- Combining the systems: the variables $w_0,\dots,w_{L-1}$, $t_1,\dots,t_h$ and the product variables are renamed injectively to $y_1,\dots,y_m$, $m=L+h+N$; an injective renaming keeps the degree, the coefficients and the number of monomials of each equation (Mathlib, `MvPolynomial.coeff_rename_mapDomain`, `MvPolynomial.support_rename_of_injective`, `MvPolynomial.totalDegree_rename_le`, `MvPolynomial.eval_rename`); evaluating a renamed polynomial is evaluating the original at the composed assignment, so renaming also preserves which assignments solve the equations.
- The output algorithm: compute the binary digits of $u$, write the $L$ binary equations as lists of (coefficient, exponent tuple) pairs, and append the fixed list for the $N+1$ product-variable equations, precomputed from $p$ with its exponent tuples placed at the renamed positions; each step is a computable operation on finite lists (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
