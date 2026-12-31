# Lexicographic column numbers of a row-wise tensor product of two matrices

Let $a_1,a_2\ge0$ be integers, and write $[m]=\{1,\ldots,m\}$, which is empty for $m=0$. Let $A_1$ and $A_2$ be matrices with the same row set $I$, with columns indexed by $[a_1]$ and $[a_2]$ and with entries in a commutative monoid written multiplicatively. The columns of their [row-wise tensor product](row-wise-tensor-product.md) are indexed by the pairs $(u_1,u_2)\in[a_1]\times[a_2]$. Number them by the bijection

$$
e:[a_1]\times[a_2]\to[a_1a_2],\qquad e(u_1,u_2)=a_2(u_1-1)+u_2.
$$

This numbering is the lexicographic order: for all pairs $(u_1,u_2)$ and $(w_1,w_2)$,

$$
e(u_1,u_2)<e(w_1,w_2)\quad\text{if and only if}\quad u_1<w_1,\ \text{or}\ u_1=w_1\ \text{and}\ u_2<w_2.
$$

In the matrix with column set $[a_1a_2]$ obtained in this way, the entry in row $i$ and column $a_2(u_1-1)+u_2$ is $A_1(i,u_1)A_2(i,u_2)$, for every $i\in I$ and every pair $(u_1,u_2)$.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §8, definition before Lemma 12, for the row-wise tensor product. <https://arxiv.org/pdf/0809.5032>
