# Resolvent polynomials and subgroups that contain the Galois group

Let $F$ be a field and let $f \in F[X]$ be a monic polynomial of degree $n \ge 1$ with $n$ distinct roots $r_1, \dots, r_n$ in a splitting field $S$ over $F$. Let $G$ be the Galois group of $f$ as a group of permutations of the indices: $G$ is the set of all $\sigma \in S_n$ for which there is a $g \in \operatorname{Gal}(S/F)$ with $g(r_i) = r_{\sigma(i)}$ for $1 \le i \le n$.

The group $S_n$ acts on the polynomial ring $F[X_1, \dots, X_n]$ by $(\sigma P)(X_1, \dots, X_n) = P(X_{\sigma(1)}, \dots, X_{\sigma(n)})$. Let $P \in F[X_1, \dots, X_n]$, let $P_1, \dots, P_m$ be the distinct polynomials among the $\sigma P$ with $\sigma \in S_n$, and for $1 \le j \le m$ let $H_j = \{ \sigma \in S_n : \sigma P_j = P_j \}$. The groups $H_1, \dots, H_m$ are the conjugates in $S_n$ of the stabiliser of $P$, possibly with repetitions. The resolvent polynomial of $f$ for $P$ is

$$
R(Y) = \prod_{j=1}^{m} \bigl( Y - P_j(r_1, \dots, r_n) \bigr).
$$

Then $R$ has its coefficients in $F$, and for each $j$ with $1 \le j \le m$ the following hold:

1. if $G \subseteq H_j$, then $P_j(r_1, \dots, r_n) \in F$;
2. if $P_j(r_1, \dots, r_n) \in F$ and this element is a simple root of $R$, then $G \subseteq H_j$.

For any given subgroup $H \subseteq S_n$ there is such a polynomial: take $M = \prod_{i=1}^n X_i^i$ and $P = \sum_{h \in H} hM$. The stabiliser of $P$ is exactly $H$, since the $n!$ translates of $M$ by $S_n$ are distinct monomials. Thus, if $P(r_1, \dots, r_n)$ is a simple root of $R$ for this $P$, then $G \subseteq H$ if and only if $P(r_1, \dots, r_n) \in F$.

## Expansion

If $g \in \operatorname{Gal}(S/F)$ induces the permutation $\sigma$, then $g$ maps $Q(r_1, \dots, r_n)$ to $(\sigma Q)(r_1, \dots, r_n)$ for every $Q \in F[X_1, \dots, X_n]$, since $g$ fixes the coefficients of $Q$. The group $S_n$ permutes $P_1, \dots, P_m$, so $g$ permutes the factors of $R$ and fixes its coefficients. Since $S/F$ is Galois, the coefficients are in $F$. If $G \subseteq H_j$, then every $g$ fixes $P_j(r_1, \dots, r_n)$, so this element is in $F$. Conversely, let this element be in $F$, and let $\sigma \in G$. Then $\sigma P_j$ is one of the polynomials $P_1, \dots, P_m$ and has the same value at $(r_1, \dots, r_n)$ as $P_j$. If this value is a simple root of $R$, it belongs to one index only, so $\sigma P_j = P_j$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Stauduhar's article for the resolvent polynomial and for the test with a simple root, compare the statement and the convention for the action on polynomials with it and give the place.

## Depends on

- [Every polynomial over a field has a splitting field](../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Galois group of a polynomial](finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/galois-group-of-a-polynomial.md)
- [Symmetric group: the group of permutations of a set](../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [The Galois group acts faithfully on the roots](finite-galois-extensions/galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md)
- [Renaming polynomial variables along a bijection](../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/renaming-variables-along-a-bijection.md)

## Proof depends on

- [Four equivalent characterizations of finite Galois extensions](finite-galois-extensions/galois-extension-characterization.md)

## Related topics

- [The cubic resolvent from the three pairings of four roots](finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/pairing-resolvent.md)
- [The discriminant detects even Galois permutations](finite-galois-extensions/solvability-by-radicals/cubic-and-quartic-galois-groups/the-alternating-fixed-field.md)

## Sources

- R. P. Stauduhar, "The determination of Galois groups", *Mathematics of Computation* 27 (1973), 981–996 (not read; unverified).
- D. A. Cox, *Galois Theory*, 2nd ed., John Wiley & Sons, 2012 (not read; unverified).
