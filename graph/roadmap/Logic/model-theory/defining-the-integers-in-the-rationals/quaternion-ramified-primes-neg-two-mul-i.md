# Proposition 10(c), the case of primes

Let $p \equiv 1 \pmod 4$ and $q \equiv 3 \pmod 4$
be primes with $p$ not a square modulo $q$. Then $\Delta_{-2p,q} \cap \Delta_{2p,q} = \{p\}$.
Koenigsmann's statement, for primes $p \equiv 1$ and $q \equiv 3 \pmod 8$, is the special case.

By quadratic reciprocity $(q/p) = (p/q) = -1$, so $p$ lies in both sets; $q$ lies in at most one of
them, as $(-1/q) = -1$ makes $(-2p/q) = -(2p/q)$; $2 \notin \Delta_{-2p,q}$ when
$q \equiv 3 \pmod 8$ and $2 \notin \Delta_{2p,q}$ when $q \equiv 7 \pmod 8$, by the $2$-adic formula
for $p \equiv 1, 5 \pmod 8$; and every other prime has $v_\ell(q) = 0$ and an $\ell$-unit $2p$.
(The preprint's proof lists $\Delta_{-2p,q} = \{p\}$ and $\Delta_{2p,q} = \{p, q\}$; $q$ in fact
lies in exactly one of the two sets, which is all the argument needs, so the intersection is
$\{p\}$ as claimed.)

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93; preprint arXiv:1011.3424v2 (13 Nov 2013), Proposition 10(c), p. 9: "In particular, if $p$ is a prime $\equiv 1 \bmod 8$ and $q$ is a prime $\equiv 3 \bmod 8$ with $\left(\frac{p}{q}\right) = -1$ then $\mathbb{Z}_{(p)} = R^{[1]}_{p,q}$", with its proof, p. 10: "by quadratic reciprocity, $\left(\frac{q}{p}\right) = -1$".
