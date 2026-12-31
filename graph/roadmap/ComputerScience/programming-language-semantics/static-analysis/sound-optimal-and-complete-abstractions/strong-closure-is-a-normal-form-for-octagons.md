# Strong closure for nonempty rational and real octagons

Let $K$ be $\mathbb Q$ or $\mathbb R$ and let $n$ be a nonnegative integer. A [difference-bound matrix](difference-bound-matrices-and-octagons.md) $m$ has entries in $K\cup\{+\infty\}$ indexed by pairs of signed forms of the $n$ variables. For $s\in K^n$, put $\hat s_{2k}=s_k$ and $\hat s_{2k+1}=-s_k$ for $0\le k < n$. Write $\bar i$ for the opposite form of $i$. The octagon is

$$
D^+(m)=\{s\in K^n\mid \hat s_j-\hat s_i\le m_{ij}\text{ for all }i,j\}.
$$

The matrix is *coherent* if $m_{ij}=m_{\bar j\,\bar i}$ for all $i,j$. It is *strongly closed* if it is coherent and, for all $i,j,k$ indexing signed forms,

$$
m_{ii}=0,\qquad m_{ij}\le m_{ik}+m_{kj},\qquad
m_{ij}+m_{ij}\le m_{i\bar i}+m_{\bar j j}.
$$

## Strong closure

Start with $m$ and process variables $k=0,\ldots,n-1$ in order. In each round write $u$ for the current matrix and $p=2k$, $q=2k+1$. First set $v_{ii}=0$ and, for $i\ne j$, take

$$
v_{ij}=\min\bigl(u_{ij},\ u_{ip}+u_{pj},\ u_{iq}+u_{qj},\ u_{ip}+u_{pq}+u_{qj},\ u_{iq}+u_{qp}+u_{pj}\bigr).
$$

Then replace the current matrix by the one with entries

$$
\min\bigl(v_{ij},\ (v_{i\bar i}+v_{\bar j j})/2\bigr).
$$

A sum with $+\infty$ and half of $+\infty$ both give $+\infty$. The result after $n$ rounds is $m^\bullet$, the *strong closure*. With no variables there are no rounds or constraints, and the unique empty assignment satisfies all bounds.

## Normal form

Suppose $m$ is coherent and $D^+(m)$ is nonempty. Compare matrices on the same signed forms, with bounds in $K\cup\{+\infty\}$, entry by entry.

1. **Fixed points.** $m=m^\bullet$ if and only if $m$ is strongly closed.
2. **Saturation.** For each $i,j$ and $a\in K$ with $m^\bullet_{ij}=a$, there is an $s\in D^+(m)$ with $\hat s_j-\hat s_i=a$.
3. **Least representation.** The matrix $m^\bullet$ is coherent, $D^+(m^\bullet)=D^+(m)$, and $m^\bullet\le b$ for every coherent $b$ with $D^+(b)=D^+(m)$.
4. **Comparison.** For every coherent $b$ with $D^+(b)$ nonempty, $D^+(m)\subseteq D^+(b)$ if and only if $m^\bullet\le b$, and $D^+(m)=D^+(b)$ if and only if $m^\bullet=b^\bullet$.

## Remarks

These examples and the cost count are separate from the normal-form theorem.

- With one variable and every entry infinite, the five-term minimum alone would leave the diagonal infinite. Setting it to zero tightens the matrix without excluding any assignment.
- With two variables, start with zero diagonal, the bounds $2x\le 2$ and $2y\le 4$, and no other finite entries. The triangle inequalities already hold, but the halving step supplies the missing bound $x+y\le 3$.
- Each round computes two tables of $(2n)^2$ entries. Counting one unit per entry gives $8n^3$ units, not a bound on the bit cost of arithmetic.
- For one **integer** variable, take zero diagonal and just one finite off-diagonal bound $2x\le 2c+1$, with $c\in\mathbb Z$. Strong closure computed over the rationals leaves this bound alone, although $2x\le 2c$ defines the same integer solutions. See [tight closure for integer octagons](../../abstract-interpretation/numerical-abstract-domains/tight-closure-for-integer-octagons.md).

## Sources

- A. Miné, "The octagon abstract domain", *Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001)*, IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836, author copy <https://arxiv.org/abs/cs/0703084>: Section V.C (Definition 1 of strongly closed DBMs, the strong closure algorithm of Figure 8 and its $O(N^3)$ cost, and Theorem 4 for $\mathbb{I} \ne \mathbb{Z}$), Section V.D (the failure over $\mathbb{Z}$) and Section VI.A (Theorem 5, equality and inclusion testing).
