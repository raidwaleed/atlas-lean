/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Rep.Internal.PermutationDimension

/-!
# Projective dimension of permutation representations

Let `k` be a commutative ring, `G` a group and `S` a `G`-set, with permutation representation
`Rep.ofMulAction k G S` on `k[S]`. If every point stabiliser is finite of order invertible in `k`,
the permutation representation is projective. If `S` is transitive and its point stabiliser is the
union of an increasing sequence of finite subgroups `Aₙ` of invertible order, it has projective
dimension at most one: there is a short exact sequence
`0 ⟶ k[⊔ₙ G/Aₙ] ⟶ k[⊔ₙ G/Aₙ] ⟶ k[S] ⟶ 0`, whose first map is the identity minus the map induced
by the projections `G/Aₙ → G/Aₙ₊₁`.

## Main results

* `MonoidAlgebra.exists_eq_sub_mapDomain`: the kernel of the push-forward along a map whose fibres
  are the orbits of a self-map `τ` consists of the elements `g - τ_* g`.
* `Rep.ofMulAction_projective`: projectivity for finite stabilisers of invertible order.
* `Rep.telescopeComplex_shortExact`: the short exact sequence above.
* `Rep.ofMulAction_hasProjectiveDimensionLT_two`: projective dimension at most one.
* `Rep.subsingleton_ext_one_ofMulAction`: a criterion for the vanishing of the first extension
  group of a permutation representation.
-/

@[expose] public section

open CategoryTheory Limits
open scoped MonoidAlgebra

universe u

/-! ### Shifts on the free module on a set -/

namespace MonoidAlgebra

variable {k : Type*} [Ring k] {S Y : Type*}

/-- **No fixed vectors under a level-raising push-forward.** Let $k$ be a ring, $\tau \colon S \to
S$ a map, and $\ell \colon S \to \mathbb{Z}$ a function with $\ell(\tau(s)) = \ell(s) + 1$ for every
$s \in S$. If an element $f$ of the free module $k[S]$ satisfies $\tau_* f = f$, then $f = 0$. -/
theorem eq_zero_of_mapDomain_eq_self (τ : S → S) (level : S → ℤ)
    (hτ : ∀ s, level (τ s) = level s + 1) {f : k[S]} (hf : mapDomainLinearMap k k τ f = f) :
    f = 0 := by
  classical
  by_contra hne
  have hne' : f.coeff ≠ 0 := fun h => hne (MonoidAlgebra.ext h)
  obtain ⟨s, hs, hmin⟩ :=
    f.coeff.support.exists_min_image level (Finsupp.support_nonempty_iff.2 hne')
  have h : s ∈ (f.coeff.mapDomain τ).support := by
    rwa [← coeff_mapDomainLinearMap (R := k) (S := k), hf]
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  have := hmin s' hs'
  have := hτ s'
  lia

/-- **Kernel of a push-forward as the image of a shift.** Let $k$ be a ring, $\pi \colon S \to Y$ a
surjection and $\tau \colon S \to S$ a map such that, whenever $\pi(s) = \pi(s')$, there are natural
numbers $i, j$ with $\tau^i(s) = \tau^j(s')$. Then every element $f$ of the free module $k[S]$ with
$\pi_* f = 0$ is of the form $g - \tau_* g$ for some $g \in k[S]$. -/
theorem exists_eq_sub_mapDomain (τ : S → S) (π : S → Y) (hπ : Function.Surjective π)
    (merge : ∀ s s', π s = π s' → ∃ i j : ℕ, τ^[i] s = τ^[j] s')
    {f : k[S]} (hf : mapDomainLinearMap k k π f = 0) :
    ∃ g : k[S], f = g - mapDomainLinearMap k k τ g := by
  let D : k[S] →ₗ[k] k[S] := LinearMap.id - mapDomainLinearMap k k τ
  let q := D.range.mkQ
  have hq₁ : ∀ s, q (single (τ s) 1) = q (single s 1) := by
    intro s
    symm
    refine (Submodule.Quotient.eq _).2 ⟨single s 1, ?_⟩
    simp [D]
  have hq₂ : ∀ (n : ℕ) (s : S), q (single (τ^[n] s) 1) = q (single s 1) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [Function.iterate_succ_apply', hq₁, ih]
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  have hq : q = (q ∘ₗ mapDomainLinearMap k k σ) ∘ₗ mapDomainLinearMap k k π := by
    refine lhom_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨i, j, hij⟩ := merge s (σ (π s)) (hσ (π s)).symm
    simp only [LinearMap.comp_apply, lsingle_apply, mapDomainLinearMap_single]
    rw [← hq₂ i s, hij, hq₂]
  have h0 : q f = 0 := by
    rw [hq]
    simp [hf]
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  exact ⟨g, by simpa [D] using hg.symm⟩

end MonoidAlgebra

namespace Rep

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

variable {S S' : Type u} [MulAction G S] [MulAction G S']

/-- **Projective permutation representations.** Let $k$ be a commutative ring, $G$ a group and $S$ a
$G$-set. If every point stabiliser is finite and its order is invertible in $k$, then the
permutation representation $k[S]$ is a projective object of the category of $k$-linear
representations of $G$. -/
theorem ofMulAction_projective (hfin : ∀ s : S, Finite (MulAction.stabilizer G s))
    (hinv : ∀ s : S, IsUnit (Nat.card (MulAction.stabilizer G s) : k)) :
    Projective (ofMulAction k G S) where
  factors {E X} f e he := by
    have hev (g : G) {x : S} {v : E} (h : e.hom v = f.hom (MonoidAlgebra.single x 1)) :
        e.hom (E.ρ g v) = f.hom (MonoidAlgebra.single (g • x) 1) := by
      rw [Rep.hom_comm_apply, h, ← Rep.hom_comm_apply]
      exact congrArg f.hom (Representation.ofMulAction_single g x 1)
    -- average a lift of `f x` over the stabiliser of `x`, then translate along each orbit
    have havg : ∀ x : S, ∃ v : E, (∀ h ∈ MulAction.stabilizer G x, E.ρ h v = v) ∧
        e.hom v = f.hom (MonoidAlgebra.single x 1) := fun x => by
      obtain ⟨c, hc⟩ := (Rep.epi_iff_surjective e).1 he (f.hom (MonoidAlgebra.single x 1))
      have := hfin x
      have := Fintype.ofFinite (MulAction.stabilizer G x)
      obtain ⟨u, hu⟩ := hinv x
      refine ⟨(↑u⁻¹ : k) • ∑ h : MulAction.stabilizer G x, E.ρ h c, fun g hg => ?_, ?_⟩
      · rw [map_smul, map_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulLeft ⟨g, hg⟩) _ _ fun h => by simp
      · rw [map_smul, map_sum, Finset.sum_congr rfl fun h _ => (hev h.1 hc).trans (by rw [h.2]),
          Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul, Finset.card_univ,
          ← Nat.card_eq_fintype_card, ← hu, Units.inv_mul, one_smul]
    choose a ha hea using havg
    let r : S → S := fun s => (Quotient.mk (MulAction.orbitRel G S) s).out
    choose t ht using fun s : S => show ∃ g : G, g • r s = s from MulAction.orbitRel_apply.1
      ((MulAction.orbitRel G S).symm (Quotient.mk_out (s := MulAction.orbitRel G S) s))
    refine ⟨ofMulActionHom E (fun s => E.ρ (t s) (a (r s))) fun g s => ?_,
      ofMulAction_hom_ext fun s => ?_⟩
    · have hrg : r (g • s) = r s := congrArg Quotient.out
        (Quotient.sound (s := MulAction.orbitRel G S) ⟨g, rfl⟩)
      have h1 := ha (r s) ((g * t s)⁻¹ * t (g • s)) (by
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, ht, ← hrg, ht])
      rw [hrg, ← mul_apply_eq_comp, ← map_mul]
      conv_rhs => rw [← h1, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    · rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, ofMulActionHom_single, one_smul,
        hev _ (hea _), ht]

/-! ### Telescopes over an increasing chain of subgroups -/

section Telescope

variable {Y : Type u} [MulAction G Y] (A : ℕ → Subgroup G)

namespace Telescope

variable {A}

@[simp]
private lemma proj_mk (b : Y) (hb : ∀ n, ∀ g ∈ A n, g • b = b) (n : ℕ) (g : G) :
    proj b hb ⟨n, (g : G ⧸ A n)⟩ = g • b := rfl

private lemma proj_shift (hA : Monotone A) (b : Y) (hb : ∀ n, ∀ g ∈ A n, g • b = b)
    (s : Telescope A) :
    proj b hb (shift hA s) = proj b hb s := by
  obtain ⟨n, s⟩ := s
  induction s using QuotientGroup.induction_on with
  | H s => rfl

private lemma merge (hA : Monotone A) (b : Y) (hb : ∀ n, ∀ g ∈ A n, g • b = b)
    (hstab : ∀ g : G, g • b = b → ∃ n, g ∈ A n) (s s' : Telescope A)
    (h : proj b hb s = proj b hb s') : ∃ i j : ℕ, (shift hA)^[i] s = (shift hA)^[j] s' := by
  obtain ⟨n, s⟩ := s
  obtain ⟨n', s'⟩ := s'
  induction s using QuotientGroup.induction_on with
  | H g =>
    induction s' using QuotientGroup.induction_on with
    | H g' =>
      rw [proj_mk, proj_mk] at h
      obtain ⟨m, hm⟩ := hstab (g⁻¹ * g') (by rw [mul_smul, ← h, inv_smul_smul])
      refine ⟨m + n', m + n, ?_⟩
      rw [iterate_shift, iterate_shift]
      exact mk_eq_mk (by lia) (hA (by lia) hm)

/-- For a group `G`, a sequence of subgroups `Aₙ` of `G` and an element `s` at level `n` of the
disjoint union of the coset spaces `G/Aₙ`, the stabiliser of `s` is in bijection with `Aₙ`. -/
private lemma nonempty_stabilizer_equiv (s : Telescope A) :
    Nonempty (MulAction.stabilizer G s ≃ A s.1) := by
  obtain ⟨n, s⟩ := s
  induction s using QuotientGroup.induction_on with
  | H g =>
    have h : MulAction.stabilizer G (⟨n, ((1 : G) : G ⧸ A n)⟩ : Telescope A) = A n := by
      ext
      simp [MulAction.mem_stabilizer_iff, Sigma.smul_mk, QuotientGroup.eq]
    exact ⟨((MulAction.stabilizerEquivStabilizer (g := g) (by simp [Sigma.smul_mk])).symm.trans
      (MulEquiv.subgroupCongr h)).toEquiv⟩

end Telescope

variable {A} (hA : Monotone A) (b : Y) (hbA : ∀ n, ∀ g ∈ A n, g • b = b)

/-- **Telescope complex.** Let $k$ be a commutative ring, $G$ a group, $A_0 \le A_1 \le \cdots$ an
increasing sequence of subgroups of $G$, and $b$ a point of a $G$-set $Y$ that is fixed by every
$A_n$. Write $T$ for the disjoint union of the coset spaces $G/A_n$. The telescope complex is the
complex $k[T] \to k[T] \to k[Y]$ of $k$-linear representations of $G$ whose first map is the
identity minus the map induced by $g A_n \mapsto g A_{n+1}$, and whose second map is induced by $g
A_n \mapsto g b$. -/
noncomputable abbrev telescopeComplex : ShortComplex (Rep k G) :=
  ShortComplex.mk
    (𝟙 (ofMulAction k G (Telescope A)) -
      ofMulActionMap k (Telescope.shift hA) (Telescope.shift_smul hA))
    (ofMulActionMap k (Telescope.proj b hbA) (Telescope.proj_smul b hbA)) (by
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero]
      refine ofMulAction_hom_ext fun s => ?_
      change MonoidAlgebra.mapDomainLinearMap k k _ _ =
        MonoidAlgebra.mapDomainLinearMap k k _ (MonoidAlgebra.mapDomainLinearMap k k _ _)
      simp only [MonoidAlgebra.mapDomainLinearMap_single, Telescope.proj_shift])

variable (htrans : ∀ y : Y, ∃ g : G, g • b = y) (hstab : ∀ g : G, g • b = b → ∃ n, g ∈ A n)

include htrans hstab in
/-- **Exactness of the telescope complex.** Let $k$ be a commutative ring, $G$ a group, $A_0 \le A_1
\le \cdots$ an increasing sequence of subgroups of $G$, and $b$ a point of a transitive $G$-set $Y$
whose stabiliser is the union of the $A_n$. Write $T$ for the disjoint union of the coset spaces
$G/A_n$. Then the telescope complex $0 \to k[T] \to k[T] \to k[Y] \to 0$ is short exact. -/
theorem telescopeComplex_shortExact : (telescopeComplex (k := k) hA b hbA).ShortExact where
  exact := exact_of_forall fun x hx => by
    obtain ⟨g, hg⟩ := MonoidAlgebra.exists_eq_sub_mapDomain (Telescope.shift hA)
      (Telescope.proj b hbA) (fun y => (htrans y).elim fun g hg => ⟨⟨0, (g : G ⧸ A 0)⟩, hg⟩)
      (Telescope.merge hA b hbA hstab) (f := x) hx
    exact ⟨g, hg.symm⟩
  mono_f := (Rep.mono_iff_injective _).2 <| by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine MonoidAlgebra.eq_zero_of_mapDomain_eq_self (Telescope.shift hA) (fun s => (s.1 : ℤ))
      (fun s => by simp [Telescope.shift]) ?_
    exact (sub_eq_zero.1 hv).symm
  epi_g := (Rep.epi_iff_surjective _).2 <|
    MonoidAlgebra.mapDomainLinearMap_surjective fun y =>
      (htrans y).elim fun g hg => ⟨⟨0, (g : G ⧸ A 0)⟩, hg⟩

variable (hfin : ∀ n, Finite (A n)) (hinv : ∀ n, IsUnit (Nat.card (A n) : k))

include hfin hinv in
private lemma telescope_projective : Projective (ofMulAction k G (Telescope A)) :=
  ofMulAction_projective
    (fun s => (Telescope.nonempty_stabilizer_equiv s).elim fun e => (hfin s.1).of_equiv _ e.symm)
    (fun s => (Telescope.nonempty_stabilizer_equiv s).elim fun e => Nat.card_congr e ▸ hinv s.1)

include hA hbA htrans hstab hfin hinv in
/-- **Projective dimension of a permutation representation with a locally finite stabiliser.** Let
$k$ be a commutative ring, $G$ a group and $Y$ a transitive $G$-set with a point whose stabiliser is
the union of an increasing sequence $A_0 \le A_1 \le \cdots$ of finite subgroups of $G$. If the
order of every $A_n$ is invertible in $k$, then the permutation representation $k[Y]$ has projective
dimension less than $2$. -/
theorem ofMulAction_hasProjectiveDimensionLT_two :
    HasProjectiveDimensionLT (ofMulAction k G Y) 2 := by
  have := telescope_projective hfin hinv
  have h1 : HasProjectiveDimensionLT (ofMulAction k G (Telescope A)) 1 := inferInstance
  have h2 : HasProjectiveDimensionLT (ofMulAction k G (Telescope A)) 2 :=
    hasProjectiveDimensionLT_of_ge _ 1 _ (by lia)
  exact (telescopeComplex_shortExact (k := k) hA b hbA htrans hstab).hasProjectiveDimensionLT_X₃ 1
    h1 h2

include hbA htrans hstab hfin hinv in
/-- **Vanishing of the first extension group of a permutation representation.** Let $k$ be a
commutative ring, $G$ a group and $Y$ a transitive $G$-set with a point whose stabiliser is the
union of an increasing sequence $A_0 \le A_1 \le \cdots$ of finite subgroups of $G$, each of order
invertible in $k$. Write $T$ for the disjoint union of the coset spaces $G/A_n$ and $\sigma$ for the
endomorphism of $k[T]$ induced by $g A_n \mapsto g A_{n+1}$. Let $I$ be a $k$-linear representation
of $G$ such that every morphism $k[T] \to I$ is of the form $h - h \circ \sigma$ for a morphism $h
\colon k[T] \to I$. Then $\mathrm{Ext}^1(k[Y], I) = 0$. -/
theorem subsingleton_ext_one_ofMulAction (I : Rep k G)
    (H : ∀ f : ofMulAction k G (Telescope A) ⟶ I, ∃ g : ofMulAction k G (Telescope A) ⟶ I,
      f = g - ofMulActionMap k (Telescope.shift hA) (Telescope.shift_smul hA) ≫ g) :
    Subsingleton (Abelian.Ext (ofMulAction k G Y) I 1) := by
  have := telescope_projective hfin hinv
  have hS := telescopeComplex_shortExact (k := k) hA b hbA htrans hstab
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h0 : (Abelian.Ext.mk₀ (telescopeComplex (k := k) hA b hbA).g).comp x (zero_add 1) = 0 :=
    Abelian.Ext.eq_zero_of_projective _
  obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS I x h0 (add_zero 1)
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₁
  obtain ⟨g, hg⟩ := H f
  have hf : f = (telescopeComplex (k := k) hA b hbA).f ≫ g := by
    rw [hg]
    change _ = (𝟙 _ - _) ≫ g
    rw [Preadditive.sub_comp, Category.id_comp]
  subst hx₁ hf
  rw [show Abelian.Ext.mk₀ ((telescopeComplex (k := k) hA b hbA).f ≫ g) = _ from
    (Abelian.Ext.mk₀_comp_mk₀ _ g).symm]
  exact hS.extClass_comp_assoc (Abelian.Ext.mk₀ g)

end Telescope

end Rep
