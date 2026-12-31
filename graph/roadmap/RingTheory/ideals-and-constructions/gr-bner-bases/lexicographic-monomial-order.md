# Lexicographic monomial order

Let $I$ be a linearly ordered index set whose reverse order is well founded. The **lexicographic monomial order** compares monomials by their finitely supported exponent vectors $a,b:I\to\mathbb N$. In this order $X^a<X^b$ if and only if some $i\in I$ satisfies

$$
a_i<b_i\quad\text{and}\quad a_j=b_j\quad\text{for every }j<i.
$$

Thus the least index where the exponents differ takes priority. In particular, $i<j$ gives $X_i>X_j$. If $I$ is empty the only monomial is $1$.

## Sources

- Mathlib, [`MonomialOrder.lex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/MonomialOrder.lean#L203-L209 "MonomialOrder.lex"), [`MonomialOrder.lex_lt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/MonomialOrder.lean#L214-L215 "MonomialOrder.lex_lt_iff") and [`Finsupp.Lex.lt_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finsupp/Lex.lean#L56-L58 "Finsupp.Lex.lt_iff").
