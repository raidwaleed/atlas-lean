# The chase for functional dependencies terminates with a unique result

Let $I$ be a finite atom set over a relational schema, whose terms are constants or variables from a linearly ordered set, and let
$\Sigma$ assign to each relation name a set of functional dependencies on its attributes. Steps, finite runs and chase sequences are
those of the [chase for functional dependencies](the-chase-for-functional-dependencies-on-sets-of-atoms.md). Then:

1. There is no [infinite run](infinite-run-of-the-fd-chase.md) from $I$ under $\Sigma$.
2. Every finite run from $I$ that ends in an atom set $J$ extends to a chase sequence: some chase sequence $t$ of $J$ under $\Sigma$,
   appended to the run, gives a chase sequence of $I$ under $\Sigma$ with the outcome of $t$.
3. Any two chase sequences of $I$ under $\Sigma$ have the same outcome, the symbol $\bot$ or the same atom set.
4. The [chase homomorphisms](chase-homomorphism-of-a-successful-fd-chase-sequence.md) $h_s, h_{s'}$ of any two successful chase
   sequences of $I$ under $\Sigma$ have the same image, $h_s(I) = h_{s'}(I)$.
5. For every finite atom set $J$ and every non-failing step from $J$ to $J'$ under $\Sigma$, the terms that occur in $J'$ form a
   proper subset of those that occur in $J$, so the number of distinct terms decreases.

In particular, a non-failing step only identifies terms: by definition it replaces one variable by another term everywhere.

## Proof sketch

A non-failing step removes the replaced variable from the terms that occur and brings in no new term. This gives item 5, and items 1
and 2 follow, since the number of distinct terms is finite. Let $g$ be a term map for which $g(I)$ satisfies every dependency of
$\Sigma$. If a step replaces $x$ by a term $b$, then $g(x) = g(b)$, so $g$ does not change when a replacement of a run from $I$ is applied
first. For a successful sequence $s$, the atom set $h_s(I)$ is its outcome and satisfies every dependency of $\Sigma$.
For two successful sequences $s$ and $s'$ this gives $h_{s'} \circ h_s = h_{s'}$ and $h_s \circ h_{s'} = h_s$. Each of the two
maps fixes the constants and sends every variable to a constant or to a variable that is not larger, so $h_s = h_{s'}$, and the
two outcomes $h_s(I)$ and $h_{s'}(I)$ are equal. If $s$ is successful, no sequence $s'$ fails: a failing step would give two distinct
constants with the same image under $h_s$.

The proof uses [The chosen replacement is applicable at each index of an infinite run](../step-2.md) and
[Image of a successful chase homomorphism](../map-hom.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemmas 10.6, 10.7 and 10.9 (image equality) (pp. 72–73); proofs deferred there to the chase for equality-generating dependencies.
