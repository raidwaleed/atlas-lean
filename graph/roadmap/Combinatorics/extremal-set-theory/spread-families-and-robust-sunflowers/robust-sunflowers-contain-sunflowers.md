# Robust sunflowers contain sunflowers

Let $X$ be a finite set and $r \ge 2$ an integer. If a family $\mathcal{F}$ of subsets of $X$ is a $(1/r, 1/r)$-[robust sunflower](robust-sunflowers-and-satisfying-systems.md) with kernel $K$, then $\mathcal{F}$ contains $r$ distinct members $F_1, \dots, F_r$ whose petals $F_i \setminus K$ are pairwise disjoint, i.e. an $r$-sunflower. (With the convention $1/0 = 0$ the hypothesis is impossible for $r = 0, 1$.)

For $r\ge2$ the same conclusion holds on an infinite ground set when the petal event is measurable, by the same proof: the colour classes have the same Bernoulli marginals, and the union bound uses only the $r$ classes. This is not part of the formal statement.

## Proof sketch

Colour each element of $X \setminus K$ independently and uniformly with one of $r$ colours; each colour class $W_i$ is a $1/r$-random subset, so it fails to contain a petal with probability strictly less than $1/r$. Here the event depends only on the elements outside $K$. By the union bound, with positive probability every colour class contains some petal $F_i \setminus K$; these petals lie in disjoint colour classes, hence are pairwise disjoint. No petal is empty because $K \notin \mathcal{F}$, so the chosen members are distinct, and $F_1, \dots, F_r$ form an $r$-sunflower.

## Sources

- Ryan Alweiss, Shachar Lovett, Kewen Wu, Jiapeng Zhang, "Improved bounds for the sunflower lemma", Annals of Mathematics 194(3) (2021), STOC (2020); arXiv:1908.08483.
- Anup Rao, "Coding for sunflowers", Discrete Analysis 2020:2 (2020); arXiv:1909.04774.
