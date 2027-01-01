# Cartan's lemma on sums of wedge products over a field

Let $K$ be a field of any characteristic, two included, and let $V$ be a vector space over $K$, of finite or infinite dimension. In the exterior square $\Lambda^2 V$ one has $v \wedge v = 0$ for all $v \in V$. Let $p \ge 1$, let $v_1, \dots, v_p \in V$ be linearly independent, and let $w_1, \dots, w_p \in V$. Then

$$
v_1 \wedge w_1 + v_2 \wedge w_2 + \dots + v_p \wedge w_p = 0 \quad \text{in } \Lambda^2 V
$$

if and only if there are $a_{ij} \in K$ for $1 \le i, j \le p$ with

$$
w_i = \sum_{j=1}^{p} a_{ij} v_j \quad \text{and} \quad a_{ij} = a_{ji} \qquad \text{for all } i, j.
$$

## Expansion

Extend $v_1, \dots, v_p$ to a basis of $V$ by a set $E$ of further vectors. The products $v_i \wedge v_j$ with $i < j$, the products $v_i \wedge e$ with $e \in E$, and the products of two different elements of $E$, one for each pair, form a basis of $\Lambda^2 V$. In this basis of $V$ one has $w_i = \sum_j a_{ij} v_j + u_i$, where $u_i$ is a linear combination of elements of $E$. Since $v_i \wedge v_i = 0$ and $v_j \wedge v_i = - v_i \wedge v_j$, the sum of the $v_i \wedge w_i$ is the sum of the $(a_{ij} - a_{ji})\, v_i \wedge v_j$ over $i < j$ plus the sum of the $v_i \wedge u_i$. It is $0$ if and only if all coefficients in the basis of $\Lambda^2 V$ are $0$, that is, if and only if $a_{ij} = a_{ji}$ for $i < j$ and all $u_i$ are $0$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Bryant and his coauthors for Cartan's lemma, compare the statement with it, in particular the field, and give the place.

## Depends on

- [Linearizing alternating maps](../universal-property-of-an-exterior-power/linearizing-alternating-maps.md), for the exterior square

## Proof depends on

- [Extending a linearly independent set within a larger set](../../../bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md), for the basis of $V$

## Sources

- R. L. Bryant, S. S. Chern, R. B. Gardner, H. L. Goldschmidt and P. A. Griffiths, *Exterior Differential Systems*, Mathematical Sciences Research Institute Publications 18, Springer, 1991 (not read; unverified).
