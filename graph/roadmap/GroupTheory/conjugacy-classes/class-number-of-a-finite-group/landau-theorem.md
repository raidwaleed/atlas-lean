# Landau's theorem on finite groups with a given number of conjugacy classes

Let $k \ge 1$ be an integer. Then, up to isomorphism, there are only finitely many finite groups that have exactly $k$ conjugacy classes.

## Expansion

Let $G$ be a finite group with exactly $k$ conjugacy classes, and let $c_1, \dots, c_k$ be the orders of the centralizers of representatives of these classes, where the first representative is $1$. The class of the $i$-th representative has $|G| / c_i$ elements, so

$$\frac{1}{c_1} + \dots + \frac{1}{c_k} = 1 \qquad \text{and} \qquad c_1 = |G|.$$

For a given rational number $q > 0$ the equation $1/n_1 + \dots + 1/n_k = q$ has only finitely many solutions in positive integers. Indeed, the smallest of the numbers $n_i$ is at most $k/q$, and for each possible value of it one uses induction on $k$ for the other numbers. So $|G|$ is bounded in terms of $k$. There are only finitely many groups of each finite order up to isomorphism. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Landau's article, whose title is about quadratic forms, for the finiteness of the number of finite groups with a given number of conjugacy classes, check that this is the right article, compare the statement with it and give the place.

## Depends on

- [Conjugacy class](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)
- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [The class equation in terms of centralizer indices](../conjugation-and-the-class-equation/class-equation-by-centralizer-indices.md)
- [Centralizer of a subset of a group](../conjugation-and-the-class-equation/centralizer.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)

## Related topics

- [Finitely generated groups with exactly two conjugacy classes](../groups-with-two-conjugacy-classes/exists-fgtwo-conjugacy-classes-holds.md)

## Sources

- E. Landau, *Über die Klassenzahl der binären quadratischen Formen von negativer Discriminante*, Mathematische Annalen 56 (1903), 671–676 (not read; unverified).
