# Row-wise tensor product of matrices

Let $I$ be a set, let $J$ be a finite set, and for each $j\in J$ let $C_j$ be a set and $A_j$ a matrix with rows indexed by $I$ and columns indexed by $C_j$. The entries lie in one commutative monoid, written multiplicatively, for instance the real numbers under multiplication. The **row-wise tensor product** of the family $(A_j)_{j\in J}$ is the matrix $A$ with row set $I$ and column set $\prod_{j\in J}C_j$ defined by

$$
A(i,u)=\prod_{j\in J}A_j(i,u_j),\qquad i\in I,\quad u=(u_j)_{j\in J}\in\prod_{j\in J}C_j.
$$

When $J$ is empty there is one column, the empty tuple, and all its entries are $1$.

See [Lexicographic column numbers of a row-wise tensor product of two matrices](lexicographic-columns-of-a-row-wise-tensor-product.md) for the numbering of the columns when there are two factors.

## Remarks

For positive integers $n,q,a_1,\ldots,a_q$ and real matrices $A_1,\ldots,A_q$, where $A_j$ has $n$ rows and $a_j$ columns, take $I=\{1,\ldots,n\}$, $J=\{1,\ldots,q\}$ and $C_j=\{1,\ldots,a_j\}$. The product is then written $\bigotimes_{j=1}^q{}^{\mathrm{row}} A_j$; it has $n$ rows and $a_1\cdots a_q$ columns. For $q=1$ it is $A_1$, when the column $(u_1)$ is identified with $u_1$. This is not part of the definition.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §8, definition before Lemma 12 and the iterated product in Lemma 13 (arXiv pp. 22–23). <https://arxiv.org/pdf/0809.5032>
