# Stone–von Neumann uniqueness theorem

Fix $n\ge1$. Every strongly continuous representation of the Weyl form of the canonical commutation relations for $n$ degrees of freedom on a separable complex Hilbert space is unitarily equivalent to a direct sum of copies of the Schrödinger representation on $L^2(\mathbb{R}^n)$.

A representation of the Weyl relations on a complex Hilbert space $H$ is a pair $(U,V)$ of strongly continuous unitary representations of the additive group $\mathbb{R}^n$ on $H$ such that, with $a\cdot b=\sum_{k=1}^na_kb_k$,

$$
U(a)V(b)=e^{-ia\cdot b}\,V(b)U(a)\qquad(a,b\in\mathbb{R}^n).
$$

The Schrödinger representation $(U_S,V_S)$ acts on $L^2(\mathbb{R}^n)$, with Lebesgue measure, by translation and modulation:

$$
(U_S(a)\psi)(x)=\psi(x-a),\qquad(V_S(b)\psi)(x)=e^{ib\cdot x}\psi(x).
$$

The theorem states that for every representation $(U,V)$ of the Weyl relations on a separable complex Hilbert space $H$ there are a countable set $J$ (finite or countably infinite, and empty exactly when $H=\{0\}$) and a unitary operator $W:H\to\bigoplus_{j\in J}L^2(\mathbb{R}^n)$ onto the Hilbert direct sum such that, for all $a,b\in\mathbb{R}^n$,

$$
WU(a)W^{-1}=\bigoplus_{j\in J}U_S(a),\qquad WV(b)W^{-1}=\bigoplus_{j\in J}V_S(b),
$$

where the operators on the right act on each coordinate as $U_S(a)$ and $V_S(b)$.

In particular, every irreducible representation of the Weyl relations on a nonzero separable complex Hilbert space is unitarily equivalent to the Schrödinger representation. The cardinality of $J$ is determined by $(U,V)$.

## Depends on

- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), for the inner product of $H$.
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md), for the completeness of $H$.
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Strongly Continuous Unitary Representation](../../../../operator-algebras/c-star-dynamical-systems/covariant-representation/strongly-continuous-unitary-representati.md)
- [Representation of the Weyl relations](representations-of-the-weyl-relations/representation-of-the-weyl-relations.md)
- [Irreducible representation of the Weyl relations](representations-of-the-weyl-relations/irreducible-representation-of-the-weyl-relations.md)
- [Schrödinger representation of the Weyl relations](representations-of-the-weyl-relations/schrodinger-representation.md)
- [Hilbert direct sum of a family of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-of-a-family.md)
- [Direct sums of copies of a representation of the Weyl relations](representations-of-the-weyl-relations/direct-sums-of-copies-of-a-representation.md)

## Related topics

- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Stone–von Neumann theorem for Heisenberg groups over local fields](../../../../../RepresentationTheory/automorphic-representations/theta-correspondence/stone-von-neumann-theorem.md) — its unitary form (item 2) with $F=\mathbb{R}$ gives uniqueness of the irreducible unitary representation with a given central character; this page also decomposes representations of arbitrary multiplicity as direct sums.
- [Heisenberg commutation relations and Fourier intertwining](../../../../harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md) — translation and modulation on $L^2(\mathbb{R}^d)$ in the $2\pi$-normalized convention.
- [No finite-dimensional canonical commutation relation](../../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/no-finite-dim-canonical-commutator.md)
- [Failure of Stone–von Neumann uniqueness for infinitely many degrees of freedom](failure-of-stone-von-neumann-infinite-dof.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Weyl operators and their product law](representations-of-the-weyl-relations/weyl-operators-and-their-product-law.md)
- [Von Neumann's Gaussian projection](representations-of-the-weyl-relations/gaussian-projection-of-a-representation.md)
- [The Gaussian projection of a nonzero representation is nonzero](representations-of-the-weyl-relations/gaussian-projection-is-nonzero.md)
- [The Gaussian projection of the Schrödinger representation has rank one](representations-of-the-weyl-relations/gaussian-projection-of-the-schrodinger-representation.md)
- [Irreducibility of the Schrödinger representation](representations-of-the-weyl-relations/irreducibility-of-the-schrodinger-representation.md)
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [A separable Hilbert space admits a countable Hilbert basis](../../../../hilbert-spaces/separable-hilbert-spaces/exists-countable-hilbert-basis.md)
- [Isometric extension along maps with dense range](../../../../../Probability/markov-chains/autoregressive-processes/spectral-analysis-of-stationary-series/isometric-extension-along-maps-with-dense-range.md)
- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md)

## Proof sketch

Von Neumann's proof (1931, as credited by Prasad, §4.3) uses the [Gaussian projection](representations-of-the-weyl-relations/gaussian-projection-of-a-representation.md) $P$ of the representation, a nonzero orthogonal projection in every nonzero representation with $P\,W(a,b)\,P$ a scalar multiple of $P$ for the [Weyl operators](representations-of-the-weyl-relations/weyl-operators-and-their-product-law.md) $W(a,b)$; each unit vector in its range generates a copy of the Schrödinger representation.

## Sources

- Amritanshu Prasad, "An easy proof of the Stone–von Neumann–Mackey theorem", *Expositiones Mathematicae* 29 (2011), 110–118 ([arXiv:0912.0574v1](https://arxiv.org/abs/0912.0574v1)), §4.1, Theorem (Stone–von Neumann–Mackey) (taken for $L=\mathbb{R}^n$; uses the $2\pi$-scaled commutation relation $[T_x,M_\chi]=e^{-2\pi i\chi(x)}$, equivalent to the Weyl relation above under $b\mapsto b/(2\pi)$).
- Brian C. Hall, *Quantum Theory for Mathematicians*, Graduate Texts in Mathematics 267, Springer, 2013, Chapter 14 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §22.4 and §26.3 (not read; unverified).
- John von Neumann, "Die Eindeutigkeit der Schrödingerschen Operatoren", *Mathematische Annalen* 104 (1931), 570–578, for the original proof, as credited by Prasad, §4.3.
