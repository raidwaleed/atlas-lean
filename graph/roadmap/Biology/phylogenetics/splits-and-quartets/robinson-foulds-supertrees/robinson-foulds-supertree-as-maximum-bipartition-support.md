# Robinson–Foulds supertree as maximum bipartition support

Let $X$ be a finite set of taxa and let $\mathcal T=(t_i)_{i\in I}$ be a finite family of unrooted
phylogenetic trees, polytomies and repetitions allowed, whose leaf sets $L(t_i)\subseteq X$ cover
$X$. Write $\mathrm{Bip}(t)$ for the set of bipartitions of a tree $t$, the trivial ones included.

For an [unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
$T$ on $X$, let

$$\mathrm{RF}(T,\mathcal T)=\sum_{i\in I}\bigl|\mathrm{Bip}(T|_{L(t_i)})\,\triangle\,\mathrm{Bip}(t_i)\bigr|,$$

where the bipartitions of $T|_{L(t_i)}$ are the restrictions $[A\cap L(t_i),B\cap L(t_i)]$, with both
parts nonempty, of the bipartitions $[A,B]$ of $T$. Let $\sigma(T,\mathcal T)$ be the number of pairs
of an index $i$ and a bipartition $[A',B']$ of $t_i$ such that $T$ has a bipartition $[A,B]$ with
$A'=L(t_i)\cap A$ and $B'=L(t_i)\cap B$.

**Theorem.** An unrooted binary phylogenetic tree $T$ on $X$ minimizes $\mathrm{RF}(\cdot,\mathcal T)$
over all unrooted binary phylogenetic trees on $X$ if and only if it maximizes
$\sigma(\cdot,\mathcal T)$ over them:

$$\mathrm{RF}(T,\mathcal T)\le\mathrm{RF}(T',\mathcal T)\ \text{ for all }T'
\quad\Longleftrightarrow\quad
\sigma(T',\mathcal T)\le\sigma(T,\mathcal T)\ \text{ for all }T'.$$

See [Robinson–Foulds supertree](robinson-foulds-supertree.md) for the trees on the left, and
[Bipartition support of source trees for an unrooted binary tree](bipartition-support-of-source-trees.md)
for the number $\sigma(T,\mathcal T)$.

## Proof sketch

Let $t$ be a source tree with leaf set $L$. The bipartitions of $t$ counted by $\sigma$ are those that
are also bipartitions of $T|_L$, so

$$\bigl|\mathrm{Bip}(T|_L)\,\triangle\,\mathrm{Bip}(t)\bigr|
=|\mathrm{Bip}(T|_L)|+|\mathrm{Bip}(t)|-2\,|\mathrm{Bip}(T|_L)\cap\mathrm{Bip}(t)|.$$

For a binary tree $T$ on $X$ the number $|\mathrm{Bip}(T|_L)|$ is $2|L|-3$ when $|L|\ge2$, and $0$ when
$|L|=1$. The first two terms are therefore the same for all binary trees on $X$. Summing over the
source trees, $\mathrm{RF}(T,\mathcal T)+2\,\sigma(T,\mathcal T)$ does not depend on $T$.

## Sources

- P. Vachaspati, T. Warnow, "FastRFS: fast and accurate Robinson-Foulds Supertrees using constrained
  exact optimization", Bioinformatics 33 (2017), Section 2 and Section 2.1, Observation 1,
  <https://doi.org/10.1093/bioinformatics/btw600> (PMC5870905).
