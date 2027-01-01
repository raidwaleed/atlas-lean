# Normal form of a bivector over a field

Let $K$ be a field of any characteristic, two included, and let $V$ be a vector space over $K$, of finite or infinite dimension. In the exterior square $\Lambda^2 V$ one has $v \wedge v = 0$ for all $v \in V$. For every $\omega \in \Lambda^2 V$ there are an integer $r \ge 0$ and linearly independent vectors $v_1, v_2, \dots, v_{2r} \in V$ with

$$
\omega = v_1 \wedge v_2 + v_3 \wedge v_4 + \dots + v_{2r-1} \wedge v_{2r};
$$

for $r = 0$ the sum is empty and $\omega = 0$. The integer $r$ and the subspace of $V$ that is spanned by $v_1, \dots, v_{2r}$ depend only on $\omega$.

## Expansion

Only finitely many vectors occur in an expression of $\omega$, so for the existence one can suppose that $V$ has a finite basis $e_1, \dots, e_n$. Let $\omega = \sum_{i < j} a_{ij}\, e_i \wedge e_j$. If $\omega \ne 0$, then $n \ge 2$, and one can number the basis so that $a_{12} \ne 0$. Put

$$
v_1 = e_1 - a_{12}^{-1} \sum_{j \ge 3} a_{2j} e_j, \qquad v_2 = a_{12} e_2 + \sum_{j \ge 3} a_{1j} e_j.
$$

Then $v_1, v_2, e_3, \dots, e_n$ is a basis of $V$. In $v_1 \wedge v_2$ the products $e_i \wedge e_j$ with $i < j$ and $i \le 2$ have the same coefficients as in $\omega$, so $\omega - v_1 \wedge v_2$ lies in the exterior square of the span of $e_3, \dots, e_n$. One continues in this smaller space until the remaining bivector is $0$.

For the last claim, every linear form $f$ on $V$ gives a linear map from $\Lambda^2 V$ to $V$ that maps $v \wedge w$ to $f(v) w - f(w) v$. Let $U$ be the set of the images of $\omega$ under these maps for all $f$; it depends only on $\omega$. For $\omega$ in the form above, all images lie in the span of $v_1, \dots, v_{2r}$. Since these vectors are linearly independent, there is for each of them a linear form that is $1$ on it and $0$ on the others. The image of $\omega$ for this form is the other vector in the same product, or the negative of it. Since $U$ is a subspace, it is the span of $v_1, \dots, v_{2r}$, and its dimension is $2r$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Bryant and his coauthors for the normal form of an element of the exterior square, compare the statement with it, in particular the field, and give the place.

## Depends on

- [Linearizing alternating maps](../universal-property-of-an-exterior-power/linearizing-alternating-maps.md), for the exterior square

## Proof depends on

- [Linearizing alternating maps](../universal-property-of-an-exterior-power/linearizing-alternating-maps.md), for the linear map that belongs to $f$
- [Extending a linearly independent set within a larger set](../../../bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md), for the linear forms with given values

## Related topics

- [Contract Left](../contraction-on-exterior-powers/contract-left.md), for the contraction by a linear form

## Sources

- R. L. Bryant, S. S. Chern, R. B. Gardner, H. L. Goldschmidt and P. A. Griffiths, *Exterior Differential Systems*, Mathematical Sciences Research Institute Publications 18, Springer, 1991 (not read; unverified).
