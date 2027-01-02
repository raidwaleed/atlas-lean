# Larsen–Pink inductive step for symmetric subsets

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A=A^{-1}$). Let $V^-,V^+ \subseteq \mathbf{G}$ be subvarieties of complexity at most $M$, and write $d^-=\dim V^-$ and $d^+=\dim V^+$. Suppose that

$$
0 < d^- \le d^+ < \dim \mathbf{G}.
$$

Then at least one of the following three alternatives holds:

1. There is a [normal](../../group-basics/normal-subgroup.md) algebraic subgroup $H \ne \mathbf{G}$ of $\mathbf{G}$ with $\dim H > 0$ whose complexity is bounded in terms of $M$ alone.
2. $A$ is contained in a subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$.
3. There exist subvarieties $\widetilde V^-,\widetilde V^+ \subseteq \mathbf{G}$ of complexity $O_M(1)$ such that

$$
|A \cap V^-|\,|A \cap V^+|
\le 4|A^4 \cap \widetilde V^-|\,|A^4 \cap \widetilde V^+|,
$$

and, writing $\widetilde d^-=\dim \widetilde V^-$ and $\widetilde d^+=\dim \widetilde V^+$, either

$$
\widetilde d^- < d^-,
\qquad
\widetilde d^+ > d^+,
\qquad
\widetilde d^-+\widetilde d^+=d^-+d^+,
$$

or

$$
\widetilde d^-+\widetilde d^+<d^-+d^+.
$$

Here $A^4$ is the set of products $a_1a_2a_3a_4$ with $a_1,a_2,a_3,a_4\in A$, and $O_M(1)$ denotes a bound depending only on $M$. The empty set has dimension $-1$.

The set $A$ need not contain the identity, and then $A\subseteq A^4$ can fail, for example for $A=\{g\}$ with $g^2=1\ne g$. This does no harm: if $A$ is empty, the second alternative holds, and for a fixed $g_0\in A$ one has $Ag_0\subseteq A^2\subseteq A^4$, because $xy=xyaa^{-1}$ for $x,y,a\in A$, so $|A\cap X|\le|A^4\cap Xg_0|$ for every subvariety $X$, and the translate $Xg_0$ has the dimension of $X$ and complexity $O_M(1)$ if $X$ has.

The varieties $V^-$ and $V^+$ need not be irreducible. The proof uses an essential product of two varieties, and this is only sure to exist if both are [irreducible](product-conjugation-phenomenon-for-varieties.md). So the last two steps of the expansion treat irreducible varieties first and then all others, with the same factor $4$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)

## Expansion

- Define varieties of complexity at most $M$: sets $V\setminus W\subseteq\mathbb P^n(k)$ where $V$ and $W$ are projective varieties of complexity at most $M$, that is, common zero sets in $\mathbb P^n(k)$ of $m$ homogeneous polynomials of degree at most $M$ with $0\le n,m\le M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define constructible sets of complexity at most $M$: Boolean combinations of at most $M$ projective varieties of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define regular maps of complexity at most $M$: for varieties $V\subseteq\mathbb P^n(k)$ and $W\subseteq\mathbb P^m(k)$ of complexity at most $M$, maps $f:V\to W$ such that $V$ is covered by at most $M$ varieties $V_j$ of complexity at most $M$ that are open in $V$, each $f(V_j)$ lies in a standard affine chart of $\mathbb P^m(k)$, and on $V_j$ the map $f$ is $(P_{j,1}/Q_{j,1},\ldots,P_{j,m}/Q_{j,m})$ with homogeneous polynomials $P_{j,l},Q_{j,l}$ of equal degree at most $M$ and $Q_{j,l}$ nonvanishing on $V_j$ (Breuillard, Green and Tao, 2011, Section 3, definition of regular maps).
- Define algebraic groups of complexity at most $M$: varieties of complexity at most $M$ that are groups whose multiplication and inversion are regular maps of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of algebraic groups).
- Define $O_M(1)$-generic points and $O_M(1)$-Zariski open sets: a property holds for $O_M(1)$-generic points of a nonempty variety $X$ of complexity at most $M$ if it holds at every point of $X\setminus U$ for some subvariety $U\subseteq X$ of complexity $O_M(1)$ with $\dim U<\dim X$, and such a set $X\setminus U$ is $O_M(1)$-Zariski open (Breuillard, Green and Tao, 2011, Section 3, definition of generic points).
- Define an essential product of subvarieties $V,W\subseteq\mathbf G$ of complexity at most $M$: a subvariety $R\subseteq\mathbf G$ with $\dim R\le\dim V+\dim W$ for which some $O_M(1)$-Zariski open subset $X'\subseteq V\times W$ satisfies $vw\in R$ for every $(v,w)\in X'$ and, for every $r\in R$, the set $\{(v,w)\in X':vw=r\}$ is constructible of complexity $O_M(1)$ and dimension at most $\dim V+\dim W-\dim R$ (Breuillard, Green and Tao, 2011, Section 3, the lemma on generic mapping and generic fibres and the paragraph defining essential products). For irreducible $V$ and $W$ an essential product exists, by the dimension lemma on [the page on the product-conjugation phenomenon](product-conjugation-phenomenon-for-varieties.md); a union of several components need not have one.
- Prove that the composition of two regular maps of complexity at most $M$ is a regular map of complexity $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Composition]).
- Prove that the image and the preimage of a variety of complexity at most $M$ under a regular map of complexity at most $M$ are constructible sets of complexity $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Composition]).
- Prove that for nonempty varieties $V, W$ of complexity at most $M$ and a subvariety $S$ of $V \times W$ of complexity at most $M$ with $\dim S < \dim V + \dim W$, for $O_M(1)$-generic $v \in V$ the fibre $\{w \in W : (v,w) \in S\}$ has complexity $O_M(1)$ and dimension $< \dim W$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Slicing lemma]).
- Prove that a variety of complexity at most $M$ is a union of $O_M(1)$ irreducible varieties of complexity $O_M(1)$ (not covered in Breuillard, Green and Tao, 2011, Section 3).
- Prove the following for irreducible $V^-$ and $V^+$, unless one of the first two alternatives holds. There are a closed subvariety $Z\subseteq\mathbf G$ with $\dim Z<\dim\mathbf G$ and a subvariety $W\subseteq\mathbf G$, both of complexity $O_M(1)$, such that $|A\cap V^-|\,|A\cap V^+|\le4\,|A\cap Z|\,|A^4\cap W|$, and $\dim Z$ and $\dim W$ satisfy the conditions of the third alternative on $\widetilde d^-$ and $\widetilde d^+$. (Only the second count is in $A^4$.) For this choose $a\in A$ such that $a^{-1}V^-a$ and $V^+$ have an essential product $R$ with $\dim R>d^+$. It comes with a subvariety $S\subseteq V^-\times V^+$ of dimension less than $d^-+d^+$ such that $\phi(x,y)=a^{-1}xay$ maps the pairs outside $S$ to $R$, with fibres of dimension at most $d^-+d^+-\dim R$. If at least half of the pairs in $(A\cap V^-)\times(A\cap V^+)$ lie outside $S$, let $W=R$, take a fibre of $\phi$ outside $S$ with the most of these pairs, and let $Z$ be the closure of its projection to $V^-$, which is injective on the fibre. Otherwise the slicing lemma gives a subvariety $E\subseteq V^-$ with $\dim E<d^-$ such that $S_x=\{y:(x,y)\in S\}$ has dimension less than $d^+$ for every $x\in V^-\setminus E$. If at least a quarter of all pairs lie in $S$ and have $x\in E$, let $Z$ be the closure of $E$ and $W=V^+g_0$. If not, at least a quarter lie in $S$ and have $x\notin E$; let $Z$ be the closure of $S_x$ for such an $x$ with the most points of $A$ in $S_x$, and $W=V^-g_0$ (Breuillard, Green and Tao, 2011, Section 4, proof of Lemma 4.2, without the translates).
- Prove the statement for all $V^-$ and $V^+$, with the factor $4$. If one of the two counts is $0$, two points are enough for the third alternative. Otherwise let $P=O_M(1)$ be the number of pairs of irreducible components of $V^-$ and $V^+$. Some pair $(X,Y)$ of them has $|A\cap V^-|\,|A\cap V^+|\le P\,|A\cap X|\,|A\cap Y|$. If $\dim X=d^-$ and $\dim Y=d^+$, apply the previous step to $X$ and $Y$. If one of the two has a smaller dimension than that, let $Z$ be its closure and $W$ the translate of the other one by $g_0$. In both cases $|A\cap V^-|\,|A\cap V^+|\le4P\,|A\cap Z|\,|A^4\cap W|$, with the same conditions on $\dim Z$ and $\dim W$. A union of translates of $Z$ takes up the factor $P$. Put $z=\dim Z$ and $m=(z+1)P$, and choose $g_1,\dots,g_m\in A$ one after another such that $Zg_j$ misses at least one point of every irreducible component of every nonempty intersection of some of $Zg_1,\dots,Zg_{j-1}$. Since $x\in Zg_j$ means $g_j\in Z^{-1}x$, only $O_M(1)$ varieties of dimension $z<\dim\mathbf G$ are excluded; if they cover $A$, the second alternative holds. Each further translate then lowers the dimension of such an intersection, so no point lies in more than $z+1$ of the translates. Every $(A\cap Z)g_j\subseteq A^2\subseteq A^4$ has $|A\cap Z|$ points, so $Z'=Zg_1\cup\dots\cup Zg_m$ has at least $m\,|A\cap Z|/(z+1)=P\,|A\cap Z|$ points in $A^4$. It has dimension $z$ and complexity $O_M(1)$, and $\widetilde V^-=Z'$ and $\widetilde V^+=W$ satisfy the third alternative (not treated separately in Breuillard, Green and Tao, 2011).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Lemma 4.2, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
