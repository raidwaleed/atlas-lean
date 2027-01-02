# Orbifold Hurwitz numbers

Let $r\ge1$, $g\ge0$ and $n\ge1$ be integers, and let $\mu=(\mu_1,\dots,\mu_n)$ be a tuple of positive integers whose sum $d$ is divisible by $r$. Put

$$
b=2g-2+\frac dr+n,
$$

and suppose that $b\ge0$. The *$r$-orbifold Hurwitz number* $H_g^{[r]}(\mu)$ is the connected [double Hurwitz number](../simple-and-double-hurwitz-numbers.md) of genus $g$ with the profile $(r,\dots,r)$, with $d/r$ parts, over $0$ and the profile $\mu$ over $\infty$, where the $n$ preimages of $\infty$ are labelled and the preimages of $0$ are not. It has $b$ simple branch points. So

$$
H_g^{[r]}(\mu)=\frac{|\operatorname{Aut}(\mu)|}{d!}\,\#\big\{(\sigma,\tau_1,\dots,\tau_b)\big\},
$$

where $\operatorname{Aut}(\mu)$ is the group of permutations of the $n$ indices that preserve $\mu$, and the tuples consist of a permutation $\sigma$ of $\{1,\dots,d\}$ with $d/r$ cycles of length $r$ and of $b$ transpositions such that $\sigma\tau_1\cdots\tau_b$ has the cycle type $\mu$ and $\sigma,\tau_1,\dots,\tau_b$ generate a transitive group.

For $r=1$ this is the simple Hurwitz number with labelled preimages of $\infty$.

## Depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)

## Proof depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md), for the count of the double Hurwitz numbers by tuples of permutations, with the factor for the labelled preimages of $\infty$

## Expansion

First compare the labelling of the preimages and the weight of the covers with those of the cited paper. The definition then needs only the linked page.

## Sources

- N. Do, O. Leigh, and P. Norbury, *Orbifold Hurwitz numbers and Eynard–Orantin invariants*, Math. Res. Lett. 23 (2016), pp. 1281–1327, [https://doi.org/10.4310/MRL.2016.v23.n5.a3](https://doi.org/10.4310/MRL.2016.v23.n5.a3), Theorem 1, for the numbers.
