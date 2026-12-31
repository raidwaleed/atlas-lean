# Characteristic coordinates at division points

Let $g\ge1$, $\tau$ a Siegel period matrix of size $g$, $r\ge2$ even, $n=r^2$ and $D=\{0,1/r,\ldots,(r-1)/r\}^g$. The functions

$$F_{a,b}(z)=\theta_{(a,b)}(\tau,rz),\qquad a,b\in D,$$

form a basis of $T_n$. For integral vectors $u,v$, put $s=u/r$, $t=v/r$ and write $a+t=a'+k$, $b+s=b'+l$ with $a',b'\in D$ and $k,l$ integral. At $z=(u+\tau v)/n$ one has

$$F_{a,b}(z)=e(-t^t\tau t/2)\,e(-t^t(b+s)+(a')^tl)\,F_{a',b'}(0),\qquad e(x)=\exp(2\pi i x).$$

Thus, up to a common scalar, the vector there comes from the vector at zero by a permutation and diagonal rescaling. Both operations depend only on $r,u,v$ and the ordering of coordinates, not on $\tau$.

## Depends on

- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
- [Period matrices](../period-matrices.md), for the lattice and its principal polarization.
- [Torsion point](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/torsion-point.md)
- [Theta functions of a given order and their residue basis](order-theta-functions-and-their-residue-basis.md)

## Proof depends on

- [Theta function with characteristic as a translate](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char-eq-exp-mul-riemann-th.md)
- [Absolute convergence with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/has-sum-riemann-theta-char.md)
- [Quasi-periodicity of the Riemann theta function](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-add-int-cast-and-add-mul-v.md)
- [Shifting the second characteristic by an integral vector](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char-add-int-cast.md)
- [Lower bound for half-integral theta constants](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md)
- [Joint eigenvectors with distinct eigenvalue systems](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/commuting-families-and-joint-eigenvectors/exists-eq-of-sum.md), to separate the joint eigenspaces.
- [An independent family of size the dimension spans](../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)

## Expansion

Check the order of the two characteristics. Translate by $u/r$ and by $\tau v/r$ with the common multiplier removed to obtain the two characters of the basis. At division points complete the square before reducing the characteristics, keeping the factor from the second reduction.

## Sources

- J.-I. Igusa, *Theta Functions*, Grundlehren 194, Springer, 1972, Chapters IV and V, for context on theta constants and equations. The argument here uses translation operators.
