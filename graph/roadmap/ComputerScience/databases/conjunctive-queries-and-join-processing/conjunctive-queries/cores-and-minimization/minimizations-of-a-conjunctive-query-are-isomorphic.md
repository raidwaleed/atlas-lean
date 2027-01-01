# Minimizations of a conjunctive query are isomorphic

Let $\mathbf S$ be a [relational schema](../schema.md) and let $q$ be a [conjunctive query with constants](../query.md).
Any two [minimizations](../is-minimization.md) of $q$ over $\mathbf S$ are [isomorphic](../iso.md).

See [Cores of an admissible conjunctive query are isomorphic](cores-of-a-conjunctive-query-are-isomorphic.md) for cores.

## Remarks

The same holds for every [conjunctive query with constants](../query.md) $q$, admissible or not: any two queries that are equivalent to $q$ and have the fewest distinct atoms among all queries equivalent to $q$ are isomorphic (derived here). This is not part of the formal statement.

## Proof sketch

Let $q_1$ and $q_2$ be minimizations of $q$ over $\mathbf S$. They are equivalent, so by the
[homomorphism theorem](../contained-iff-hom-2.md) there are a homomorphism $h$ from $q_1$ to $q_2$ and a homomorphism $g$
from $q_2$ to $q_1$. The image of the body of $q_1$ under $h$, with the head of $q_2$, is an admissible query equivalent to
$q_2$, and its atoms are atoms of $q_2$. Since $q_2$ is a minimization, they are all the atoms of $q_2$. Every variable of
$q_2$ occurs in a body atom, and $h$ fixes constants, so every variable of $q_2$ is $h(v)$ for some variable $v$ of $q_1$.
In the same way every variable of $q_1$ is $g(w)$ for some variable $w$ of $q_2$. So the two queries have the same finite
number of variables, and $h$ restricts to a bijection from the variables of $q_1$ to those of $q_2$, and
$g$ restricts to a bijection in the other direction. The inverse of the first bijection
sends the head of $q_2$ to the head of $q_1$, and it sends each atom of $q_2$, which is the image under $h$ of an atom of
$q_1$, back to that atom. Hence $q_1$ and $q_2$ are isomorphic.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 16.7, Lemma 16.8 and Corollary 16.9 (pp. 128–129).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Proposition 6.2.9 (p. 120).
