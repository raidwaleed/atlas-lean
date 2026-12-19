# Computable coordinates for the two copies of the group rectangle

Let $G$ have a finite presentation $\langle A\mid R\rangle$ with relations $ab=c$ for $a,b,c\in A$. Let $B\subseteq A$ represent an inverse-closed generating set of $H\le G$. Take $I,J,A_1$ and the two copies $K_G^{(r)}$ of $I\times J$ from the [subgroup band](subgroup-band.md). Put $T=\mathrm{IG}(\mathcal E(B_{G,H}))$.

Use a generating alphabet $F=\{f_{ij}:i\in I,\ j\in J\}$ for $G$. With $1$ interpreted as the group identity, the values of these letters for $x,y\in A_1=A\cup\{1\}$ are

$$
f_{x,y}=1,\qquad f_{\bar x,y}=y,\qquad
f_{x,\infty}=f_{\bar x,\infty}=x.
$$

For each $r\in\{1,2\}$, the regular Green $\mathcal D$-class of $T$ containing the letters from $K_G^{(r)}$ is isomorphic to $I\times G\times J$ with multiplication

$$
(i,g,j)(k,h,l)=(i,g f_{kj}^{-1}h,l).
$$

In these coordinates the letter for $(i,j)$ in copy $r$ represents $(i,f_{ij},j)$. The isomorphism and its inverse are computable on words. In one direction, $\pi^{(r)}$ takes a nonempty word on $K_G^{(r)}$ to a row, a signed word on $F$ and a column. In the other direction, $\rho^{(r)}(i,u,j)$ produces a word on $K_G^{(r)}$ representing $(i,[u]_G,j)$ for any $i\in I$, $j\in J$ and signed word $u$ on $F$, where $[u]_G$ is its value in $G$.

## Depends on

- [The multiplication defining the subgroup band](subgroup-band.md)
- [The five classes of the subgroup band](subgroup-band-classes.md)
- [The free idempotent generated semigroup of a biordered set](free-idempotent-generated-semigroup.md)
- [Evaluation of a nonempty word in a presented semigroup](mk.md)
- [Multiplicative equivalences](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Free group and signed words](../../free-groups/free-group.md)
- [Computable functions and multi-stack machines](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Maximal subgroups over the subgroup band](subgroup-band-maximal-subgroups.md)

## Sources

- I. Dolinka, R. D. Gray and N. Ruškuc, [*On regularity and the word problem for free idempotent generated semigroups*](https://arxiv.org/abs/1412.5167v4), Proc. London Math. Soc. 114 (2017), 401–432; arXiv:1412.5167v4, §4, pp. 12–16, especially (4.1), (4.11)–(4.14) and Lemma 4.3; §7, Figure 4 and its explanation, p. 22; §8, the two maps and structure matrix just before Proposition 8.1, p. 23.
