# Dimension shifting for discrete coefficients

Let $G$ be a profinite group, $H\le G$ a closed subgroup and $A$ a discrete $G$-module. For any such module
$M$ let $I(M)$ consist of continuous functions $G\to M$, with discrete topology and action
$(sf)(t)=s f(s^{-1}t)$ for $s,t\in G$. Starting at $A_0=A$, use the short exact sequences

$$
0\longrightarrow A_j\xrightarrow{\,c_j\,} I(A_j)\longrightarrow A_{j+1}\longrightarrow 0
\qquad(j\ge 0),
$$

where $c_j(a)$ is constant with value $a$ and $A_{j+1}$ is the quotient by the constants. Restrict these
sequences to $H$. For integers $p,n\ge 0$, the composite

$$
H^n(H,A_p)\longrightarrow H^{n+p}(H,A)
$$

of the $p$ connecting homomorphisms, starting with the sequence for $j=p-1$ when $p>0$, is surjective if
$n=0$ and an isomorphism if $n>0$. For $p=0$ take the identity.

## Expansion

Supply a source for the iterated shift with continuous function modules after restriction to every closed
$H$, including surjectivity from degree zero, or formalize the shift from the acyclicity over $H$. The
abstract shift uses all functions rather than continuous ones.

## Depends on

- [Induced modules and acyclicity](../../discrete-coefficients/induced-modules-are-acyclic.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Proof depends on

- [Induced modules are cohomologically trivial](../../discrete-coefficients/induced-modules-are-cohomologically-trivial.md)
- [Cohomology as a direct limit over finite quotients](../../discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md)
- [The long exact cohomology sequence](../../discrete-coefficients/long-exact-cohomology-sequence.md)

## Sources

- R. Sharifi, *Group and Galois Cohomology*, UCLA lecture notes (undated, 79-page PDF, SHA-256 prefix
  `ca2e05b5a054`), <https://www.math.ucla.edu/~sharifi/notes/groupcoh.pdf>:
  Theorem 1.5.7, Remark 1.5.9 and Lemma 1.5.10, pp. 18–19 (coinduction), (1.7.1) and Proposition 1.7.2,
  pp. 25–26 (ordinary shift), Theorem 2.2.13 and Proposition 2.2.16, pp. 67–68 (exact sequence and finite
  quotients).
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II,
  Remark 1.13, pp. 62–63, for shifts by acyclic modules in ordinary group cohomology.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge (2006),
  <https://www.jmilne.org/math/Books/ADTnot.pdf>: Chapter I,
  Remark 0.11, p. 8, for continuous induction. The iterated assertion after restriction to a closed subgroup
  is derived here.
