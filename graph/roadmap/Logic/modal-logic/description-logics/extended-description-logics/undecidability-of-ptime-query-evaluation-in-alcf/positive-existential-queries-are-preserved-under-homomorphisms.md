# Positive existential queries are preserved under homomorphisms of interpretations

Let $\mathcal I$ and $\mathcal J$ be [interpretations](tboxes-of-alc-alci-alcf-and-alcfi.md) and $X$ a set of individual names contained in both domains. Call a map $h:\Delta^{\mathcal I}\to\Delta^{\mathcal J}$ a *homomorphism fixing $X$* if $h(a)=a$ for every $a\in X$, $h(d)\in A^{\mathcal J}$ whenever $d\in A^{\mathcal I}$ for a concept name $A$, and $(h(d),h(e))\in r^{\mathcal J}$ whenever $(d,e)\in r^{\mathcal I}$ for a role name $r$.

If such an $h$ exists, then for every [positive existential query](positive-existential-and-conjunctive-queries.md) $q(\vec x)$ and every tuple $\vec a$ from $X$ of the length of $\vec x$, including the empty tuple, $\mathcal I\models q(\vec a)$ implies $\mathcal J\models q(\vec a)$.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md), for interpretations
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)

## Proof depends on

- Induction on the formula: if an assignment $\pi$ satisfies a subformula in $\mathcal I$, then $h\circ\pi$ satisfies it in $\mathcal J$. Atoms $A(x)$ and $r(x,y)$ are preserved by the definition of a homomorphism, and conjunction and disjunction pass through directly. If $\pi[y\mapsto d]$ satisfies $\varphi$, then by the induction hypothesis $h\circ(\pi[y\mapsto d])$ satisfies $\varphi$ in $\mathcal J$, and $h\circ(\pi[y\mapsto d])=(h\circ\pi)[y\mapsto h(d)]$, so $h\circ\pi$ satisfies $\exists y\,\varphi$ with witness $h(d)$. As $h(a_i)=a_i$, the answer tuple is unchanged (plain text).

## Related results

- [Unions of conjunctive queries are preserved under homomorphisms](../../../../../ComputerScience/databases/conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/unions-of-conjunctive-queries-are-preserved-under-homomorphisms.md): the same fact for databases.

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
