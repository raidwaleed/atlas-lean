# Coboundary rule for a continuous pairing

Take a profinite group $G$ acting continuously by automorphisms on Hausdorff abelian topological groups
$A,B,C$. Let $P:A\times B\to C$ be an equivariant continuous biadditive pairing. Write $d$ for the cochain
differential, using the alternating sum of deletions in homogeneous coordinates. For continuous cochains
$u$ of degree $p\ge 0$ with values in $A$ and $v$ of degree $q\ge 0$ with values in $B$, one has

$$
d(u\cup_P v)=(du)\cup_P v+(-1)^p u\cup_P (dv)
\quad\text{in } C^{p+q+1}_{\mathrm{cts}}(G,C).
$$

## Depends on

- [Cup product of cochains with topological coefficients](continuous-cochains.md)
- [Continuous cohomology](../continuous-cohomology.md)

## Proof depends on

- [Cup product of cochains with topological coefficients](continuous-cochains.md)
- [Continuous cohomology](../continuous-cohomology.md)

## Sources

- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1 and the first display on p. 20, pp. 19–20 (continuous pairing and differential identity);
  Definition 3.2.5, p. 14, for the differential convention.
- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Theorem 1.3.3, p. 13, and Lemma 1.9.2 and Remark 1.9.3, pp. 37–38 (coordinate and sign conventions).
