# Testing subgroup membership by one equality of idempotent words

Let $G$ have a finite presentation $\langle A\mid R\rangle$ with relations $ab=c$ for $a,b,c\in A$, and let $B\subseteq A$ represent an inverse-closed generating set of $H\le G$. Put $T=\mathrm{IG}(\mathcal E(B_{G,H}))$. For $r=1,2$, write $e_r$ for the letter indexed by $(1,1)$ in the copy $K_G^{(r)}$ of the rectangle $I\times J$ in the [subgroup band](subgroup-band.md).

Use the [coordinate alphabet $F$ and maps $\rho^{(r)}$](subgroup-band-coordinates.md). For a signed word $u$ on $F$, write $[u]_G$ for its value in $G$ and $\rho_r(u)=\rho^{(r)}(1,u,1)$ for the word representing $(1,[u]_G,1)$ in copy $r$.

For every signed word $w$ on $F$, including the empty word, one has

$$
[w]_G\in H\quad\Longleftrightarrow\quad
e_1 e_2=\rho_1(w^{-1})\rho_2(w)\quad\text{in }T.
$$

Here $w^{-1}$ reverses the letters and inverts each one. The equality is in the presented semigroup, not in the band.

## Depends on

- [The multiplication defining the subgroup band](subgroup-band.md)
- [The free idempotent generated semigroup of a biordered set](free-idempotent-generated-semigroup.md)
- [Computable coordinates for the two copies of the group rectangle](subgroup-band-coordinates.md)
- [Membership problem for a fixed subset](../../presentations-and-decision-problems/membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Evaluation of a nonempty word in a presented semigroup](mk.md)

## Proof depends on

- [Equality by rewriting in a presented semigroup](mk-eq-mk-iff-rewrites.md)

## Sources

- I. Dolinka, R. D. Gray and N. Ruškuc, [*On regularity and the word problem for free idempotent generated semigroups*](https://arxiv.org/abs/1412.5167v4), Proc. London Math. Soc. 114 (2017), 401–432; arXiv:1412.5167v4, §8, Proposition 8.1 and Remark 8.2 on p. 23, proof on p. 28; for the notation, Figure 4 on p. 22 and (4.12) on p. 15.
