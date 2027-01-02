# Weight-one traces at a level free of prime cubes away from three

Let $G_{\mathbb Q}$ be the absolute Galois group of $\mathbb Q$. Let $\rho:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be a continuous surjective homomorphism with determinant the mod-three cyclotomic character. Put $R=\mathbb Z[\sqrt{-2}]$ and fix a group homomorphism $\Psi:\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(R)$ whose reduction under $\sqrt{-2}\mapsto-1$ modulo three is the identity. For every prime $q\ne3$ and every valuation subring $A$ of $\overline{\mathbb Q}$ over $q$, suppose that $|\rho(I_A)|$ is coprime to $q$, where $I_A$ is the inertia group.

There exist an integer $N>0$ and a sequence $b:\mathbb N\to R$ with all of the following properties:

- $3\mid N$ and $q^3\nmid N$ for every prime $q\ne3$.
- $b_1=1$. For every prime $p$ and $n\ge0$, $b_{pn}+e_p b_{n/p}=b_p b_n$, interpreting $b_{n/p}$ as zero if $p\nmid n$. Here $e_p=0$ if $p\mid N$ and otherwise $e_p=\chi_{-3}(p)$, the quadratic character modulo three.
- Some ring homomorphism $\iota:R\to\mathbb C$ and weight-one cusp form on $\Gamma_1(N)$ give the full width-one Fourier expansion $\sum_{n\ge0}\iota(b_n)X^n$ of that form.
- For every prime $p\nmid 3N$, every valuation subring over $p$ and every $\sigma\in G_{\mathbb Q}$ preserving it and inducing $x\mapsto x^p$ on its residue field, $b_p=\operatorname{tr}(\Psi(\rho(\sigma)))$ in $R$.

## Depends on

- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Inertia in the absolute Galois group](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/inertia-subgroup-in.md)
- [Formal Hecke eigensystems](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/is-eigensystem.md)
- [Quadratic character modulo three](../../../../NumberTheory/modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/hecke-algebras-and-deformation-rings/formal-hecke-operators-and-reduction-modulo-3-of/chi-neg-three.md)
- [Width-one Fourier coefficients](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Section of reduction modulo three](explicit-section-of-reduction-modulo-three.md), for the ring and reduction convention.
- [Cyclotomic action on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/ell-adic-cyclotomic-character-spec.md), reduced modulo three.
- [Arithmetic Frobenius at a prescribed place](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The congruence subgroup $\Gamma_1(N)$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Cusp form](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)

## Proof depends on

- [The characteristic-zero lift of the mod-three representation](characteristic-zero-lift-of-a-surjective-mod-three-representation.md)
- [The Artin exponent of a plane with tame inertia image](artin-exponent-of-a-plane-with-tame-inertia-image.md)
- [Local denominators on invariant lines over the minus-two order](local-denominators-on-invariant-lines-over-the-minus-two-order.md)
- [Recovering Hecke recurrences over a subring from local factors](recovering-hecke-recurrences-over-a-subring-from-local-factors.md)
- [Artin local datum](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-datum.md)
- [Artin local denominator](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-denominator.md), with an indeterminate in place of the analytic parameter.
- [Local Artin conductor](../../../../RingTheory/ramification/finite-ramification-conductors/artin-conductor.md)
- [Weighted codimension sum](../../../../RingTheory/ramification/finite-ramification-conductors/weighted-codimension-sum.md)
- [Existence of a valuation and Frobenius](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)
- [Inertia under restriction to a finite Galois field](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-is-maximal-inertia-eq-map-restric.md)
- [Inertia realizes the mod-three cyclotomic character at three](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-mem-inertia-subgroup-in-apply-eq.md)
- [Arithmetic Frobenius on roots of unity](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-the-lambda-adic-representations-of-eigenforms/arithmetic-frobenius-on-roots-of-unity.md), with order three away from three.
- Open input: weight-one newform matching for the odd irreducible octahedral lift $V$, including the conductor and **all** local factors. Precisely, take a normalized weight-one cusp form on $\Gamma_1(N)$ whose width-one Fourier coefficients $a_n$ are multiplicative on positive indices, with $a_1=1$. For each prime $p$ require $v_p(N)$ to be the local Artin exponent of $V$ and $\sum_{j\ge0}a_{p^j}X^j$ to be the inverse of $\det(1-XF\mid V^{I_A})$ for every place $A$ over $p$ and arithmetic Frobenius lift $F$. Compute the exponent in a finite local Galois quotient realizing the action, with inertia image the image of $I_A$.

## Expansion

Compare [Weight-one trace realization without level control](weight-one-traces-for-a-lift-of-a-surjective-mod-three-representation.md): an unspecified level does not give the required prime exponents.

The open step is the newform matching above, including local compatibility at ramified primes. Matching traces away from a finite set does not by itself identify the level of the chosen form.

Use the injection given by the section to preserve the orders of the inertia images. The local exponent vanishes exactly at trivial inertia and is at most two away from three. At three the determinant is nontrivial on inertia, so the exponent is positive. At a ramified prime the fixed space has dimension at most one: its denominator is constant or linear with integral coefficients. At an unramified prime the determinant supplies the quadratic term. Recover all Fourier coefficients over the embedded order from these factors, without changing level or bounding the exponent at three.

## Sources

- Anthropic, *Fermat's Last Theorem in Lean 4*, [tame level refinement](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_three_dvd_not_cube_dvd_of_coprime.lean#L57-L74), [initial form](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_eq_trace_lift_cuspForm.lean#L121-L144), [conductor step](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_LanglandsTunnell_exists_isWeightOneChiNegThreeRealized_three_dvd_not_cube_dvd_of_coprime.lean#L377-L389), [verification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#how-it-was-verified).
- [Formal recurrence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FormalHecke_Eigensystem.lean#L10-L12) and [weight-one realization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_LanglandsTunnell_WeightOneRealizationCarriers.lean#L15-L17).
