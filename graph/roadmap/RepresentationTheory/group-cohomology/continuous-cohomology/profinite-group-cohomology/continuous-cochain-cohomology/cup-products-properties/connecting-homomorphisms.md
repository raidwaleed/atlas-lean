# Cup products and connecting homomorphisms

Fix a profinite group $G$ and integers $p,q\ge 0$. All modules are discrete $G$-modules. For a short exact
sequence $0\to M'\to M\to M''\to 0$, regard $M'$ as a submodule and $M''$ as its quotient, and write
$\delta_M:H^n(G,M'')\to H^{n+1}(G,M')$ for the connecting homomorphism in degree $n\ge 0$.

Let $P:A\times B\to C$ be a biadditive equivariant pairing and fix such a sequence for $C$. In each case
below, $P'$ denotes the restriction with values in $C'$, and $P''$ the induced pairing with values in $C''$.

- Given such a sequence for $A$ with $P(A',B)\subseteq C'$, use $P'$ on $A'\times B$ and $P''$ on
  $A''\times B$. For $x\in H^p(G,A'')$ and $y\in H^q(G,B)$,

    $$
    \delta_C(x\cup_{P''}y)=(\delta_A x)\cup_{P'}y.
    $$

- Given such a sequence for $B$ with $P(A,B')\subseteq C'$, use $P'$ on $A\times B'$ and $P''$ on
  $A\times B''$. For $x\in H^p(G,A)$ and $y\in H^q(G,B'')$,

    $$
    \delta_C(x\cup_{P''}y)=(-1)^p x\cup_{P'}(\delta_B y).
    $$

Both equalities are in $H^{p+q+1}(G,C')$. For $P(a,b)=a\otimes b$, take the sequence for $C$ to be the
sequence tensored over $\mathbb Z$ with the fixed factor, assuming that sequence remains exact.

## Expansion

The tensor formulas for ordinary group cohomology do not cover arbitrary compatible pairings of short exact
sequences. Supply a reference for both continuous identities in this generality, or formalize them using the
connecting maps defined by continuous lifts.

## Depends on

- [Cup product through a pairing of modules](pairings.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)
- [Tensor product of discrete coefficient modules](tensor-product.md)

## Proof depends on

- [Coboundary rule for a continuous pairing](continuous-coboundary.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Proposition 1.38(c)–(d), p. 73, for the tensor identities in ordinary cohomology.
- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Theorem 1.9.5(ii)–(iii) and its proof, pp. 38–39 (tensor case); Proposition 2.2.10 and Theorem 2.2.13, pp.
  66–67 (continuous lifts and connecting maps).
- M. F. Lim, *Poitou-Tate duality over extensions of global fields*, J. Number Theory 132 (2012), 2636–2672,
  <https://arxiv.org/abs/1104.1484v3>:
  Definition 3.3.1 and the differential identity, pp. 19–20. The formulas for compatible pairings on discrete
  modules over a profinite group are derived here.
