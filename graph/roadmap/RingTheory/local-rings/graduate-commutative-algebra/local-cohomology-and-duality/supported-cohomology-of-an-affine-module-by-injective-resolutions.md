# Supported cohomology of an affine module by injective resolutions

Let $R$ be a commutative Noetherian ring with identity, $I \subseteq R$ an ideal, and $M$ any
$R$-module. Put $X = \operatorname{Spec} R$ and let $Z = V(I)$ be the set of primes containing
$I$. Write $\widetilde M$ for the associated sheaf on $X$. Its sections on a principal open
$D(f)$ are the localization $M_f$ at the powers of $f \in R$.

For a sheaf $F$ of abelian groups on $X$, let $\Gamma_Z(X,F)$ be the group of global sections
that restrict to zero on $X \setminus Z$. Write $H^i_Z(X,F)$ for the value at $F$ of the
$i$-th right derived functor of $\Gamma_Z(X,-)$. For an $R$-module $N$, let $\Gamma_I(N)$
consist of the elements annihilated by some power of $I$.
For each integer $i \ge 0$ there are isomorphisms of $R$-modules, natural in $M$,

$$
H^i_Z(X,\widetilde M) \cong (R^i\Gamma_I)(M)
\cong \varinjlim_{s \ge 0} \operatorname{Ext}^i_R(R/I^s,M) = H^i_I(M).
$$

Here $R^i\Gamma_I$ is the $i$-th right derived functor on modules. The transition maps come
from the quotient maps $R/I^{s+1} \to R/I^s$. In degree zero the comparison identifies
sections supported in $Z$ with $\Gamma_I(M)$ inside $M$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Prime spectrum and residue fields of a ring](../../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/prime-spectrum-of-a-ring.md)
- [Right derived functors from injective resolutions](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)
- [Power torsion as a functor](../../../../Algebra/not-yet-classified/torsion-functor/functor.md)
- [Local cohomology as derived power torsion](../../../../Algebra/not-yet-classified/torsion-functor/local-cohomology-functor.md)
- [Local cohomology of a module](local-cohomology.md)

## Proof depends on

- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../adic-and-derived-completion/artin-rees-lemma.md)
- [An injective sheaf is flasque](../../../../Topology/sheaves-on-spaces/flasque-sheaves/injective-is-flasque.md)
- [Flasque sheaves are acyclic](../../../../Topology/sheaves-on-spaces/flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)

## Sources

- The comparison for modules is derived here using the linked conventions for local cohomology.
- For the identification with cohomology with support over a Noetherian ring: The Stacks Project,
  version a04446e (28 July 2026), Section 47.10 (Local cohomology for Noetherian rings),
  Lemma 47.10.1, <https://stacks.math.columbia.edu/tag/0BJD> (not read; unverified).
