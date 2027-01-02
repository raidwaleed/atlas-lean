# Exceptional orbit of the last coordinate line on a non-CM power

Let $E$ be an elliptic curve over $\mathbb Q$ without complex multiplication, so
$\operatorname{End}_{\overline{\mathbb Q}}(E)=\mathbb Z$. Fix a point $P\in E(\mathbb Q)$ of infinite order
and an integer $n\ge 3$. Write $e_1,\ldots,e_n$ for the standard basis of $\mathbb Z^n$.
Choose a finite set $S\subset\mathbb Z^n$ containing zero as in the
[affine lattice lemma](lattice-automorphisms-preserving-a-finite-subset.md): its setwise stabilizer among
$v\mapsto Mv+t$ with $M\in\mathrm{GL}_n(\mathbb Z)$ and $t\in\mathbb Z^n$ consists exactly of the maps with
$t=0$ and $Me_i=e_i$ for $1\le i\lt n$.

Put $S'=\{(m_1P,\ldots,m_nP):(m_1,\ldots,m_n)\in S\}$ and blow up $E^n$ over $\mathbb Q$ at the reduced set $S'$.
Write $\pi:X\to E^n$ for the blowdown and $X_{\mathbb C}$ for the base change to $\mathbb C$.
The exceptional divisor over zero parametrizes lines in $T_0(E_{\mathbb C}^n)=(T_0 E_{\mathbb C})^n$.
Use the same nonzero tangent vector of $E_{\mathbb C}$ as a basis in every factor. The resulting projective
coordinates are independent of this choice. Let $x=[e_n]=(0:\cdots:0:1)$.

Every automorphism of $E_{\mathbb C}^n$ as a complex variety has a unique expression $v\mapsto Mv+b$,
where $M\in\mathrm{GL}_n(\mathbb Z)$ acts by integer linear combinations in the group law and $b\in E^n(\mathbb C)$.
Descent along $\pi_{\mathbb C}$ identifies $\operatorname{Aut}_{\mathbb C}(X_{\mathbb C})$ with the subgroup
having $b=0$ and $Me_i=e_i$ for $1\le i\lt n$. For a nonzero column $w\in\mathbb C^n$, write $[w]$ for its line.
The lift of $M$ acts on the exceptional divisor by $[w]\mapsto[Mw]$.
In particular the orbit is exactly

$$
\{\sigma x:\sigma\in\operatorname{Aut}_{\mathbb C}(X_{\mathbb C})\}
=\{[a]:a\in\mathbb Z^n,\ a_n=\pm1\}.
$$

The condition on $a$ requires one such representative of the line. Equivalently, after scaling its last
coordinate to $1$, all the other coordinates are integers.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Elliptic curve with complex multiplication](../../elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/elliptic-curve-with-complex-multiplication.md)
- [Affine automorphisms of the integer lattice that preserve a suitable finite set](lattice-automorphisms-preserving-a-finite-subset.md)
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for the blowup
- [Tangent space at the identity of a group scheme](../../abelian-varieties/flatness-and-etaleness-criteria-steps/tangent-space-at-the-identity.md)
- [Projective space of a vector space over a division ring](../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md), for the convention on lines

## Proof depends on

- [Blowing up commutes with flat base change](../../birational-geometry/resolution-of-singularities/blow-up-and-flat-base-change.md)
- [Descent and lifting of automorphisms of a finite point blowup of an abelian variety](descent-and-lifting-of-automorphisms-of-a-finite-point-blowup-of-an-abelian-vari.md)
- [Homomorphisms of abelian schemes and commutativity](../../abelian-varieties/homomorphisms-of-abelian-schemes.md)
- [Hilbert's Nullstellensatz](../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md), for a point of the parameter scheme
- [Rigidity lemma](../../abelian-varieties/rigidity-line-bundles-and-duality/rigidity-lemma.md), for descent of endomorphisms
- [Affine automorphisms of the integer lattice that preserve a suitable finite set](lattice-automorphisms-preserving-a-finite-subset.md), for the stabilizer
- [Differential of a sum of homomorphisms of abelian varieties](../../abelian-varieties/flatness-and-etaleness-criteria-steps/differential-of-a-product-of-morphisms.md)

## Sources

- B. Poonen, *Automorphisms mapping a point into a subvariety*, Journal of Algebraic Geometry 20(4):785–794, 2011, doi:10.1090/S1056-3911-2011-00543-2.
  Numbering follows [arXiv:0902.3571v1](https://arxiv.org/abs/0902.3571v1) (2009), §3 (pp. 2–3) (not read; unverified),
  for the setup of the orbit problem and the notation for affine automorphisms (p. 3) (not read; unverified).
- The affine description, the group identification, the action on tangent lines, and the orbit formula are derived here.
