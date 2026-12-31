/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.SemidirectProduct
import MathlibExt.GroupTheory.FreeGroup.FixedSubgroup
import MathlibExt.GroupTheory.FreeGroup.FreeByFinite

/-!
# Separating twisted conjugates of the identity

We call an automorphism `α` boundary closed if finite quotients detect membership in the set
of all `w⁻¹ * α w`. For a free group of finite rank this holds when some positive power is
inner, by considering conjugates of the generator of the cyclic factor in the semidirect product.

We also collect the finite-index refinements, fixed subgroups and telescoping products needed
to descend from a power of an automorphism to the automorphism itself.
-/

namespace MathlibExt.GroupTheory.FreeByCyclic.Internal

open Multiplicative SemidirectProduct
open MathlibExt.GroupTheory.FreeByFinite.Internal

-- Each finite quotient contains the residue of `b` among those of `w⁻¹ * α w`.
@[expose, nolint docBlame]
public def Approximates {G : Type} [Group G] (α : MulAut G) (b : G) : Prop :=
  ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex], ∃ w : G,
    QuotientGroup.mk' N (w⁻¹ * α w) = QuotientGroup.mk' N b

-- Finite quotients detect membership in the image of `w ↦ w⁻¹ * α w`.
@[expose, nolint docBlame] public def BoundaryClosed {G : Type} [Group G] (α : MulAut G) : Prop :=
  ∀ b : G, Approximates α b → ∃ w : G, w⁻¹ * α w = b

variable {F : Type*} [Group F]

-- The permutation `q ↦ w⁻¹ * q * α w` of `F`.
@[expose, nolint docBlame] public def twist (α : MulAut F) (w : F) : Equiv.Perm F where
  toFun q := w⁻¹ * q * α w
  invFun q := w * q * (α w)⁻¹
  left_inv q := by group
  right_inv q := by group

-- The twist in coordinates.
public theorem twist_apply (α : MulAut F) (w q : F) : twist α w q = w⁻¹ * q * α w := rfl

-- Twisting by a product is twisting successively.
public theorem twist_mul (α : MulAut F) (w v q : F) :
    twist α (w * v) q = twist α v (twist α w q) := by
  simp [twist_apply, mul_assoc]

section Generation

variable {G : Type} [Group G]

-- The subgroup of the elements fixed by `α`.
@[expose, nolint docBlame]
public def fixedSub (α : MulAut G) : Subgroup G := α.toMonoidHom.eqLocus (MonoidHom.id _)

-- The fixed subgroup of an automorphism of a free group of finite rank is finitely generated.
public theorem fixed_fg {ι : Type} [Finite ι] (α : MulAut (FreeGroup ι)) :
    Group.FG (fixedSub α) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f := FreeGroup.freeGroupCongr e
  have h : Group.FG (fixedSub (MulAut.congr f α)) :=
    FreeGroup.fg_fixedSubgroup (MulAut.congr f α)
  have he : (fixedSub (MulAut.congr f α)).map f.symm.toMonoidHom = fixedSub α := by
    ext z
    rw [Subgroup.mem_map_equiv]
    change f (α (f.symm (f z))) = f z ↔ α z = z
    rw [MulEquiv.symm_apply_apply, f.injective.eq_iff]
  rw [← he]
  exact Group.fg_of_surjective (f.symm.toMonoidHom.subgroupMap_surjective _)

end Generation

section BoundaryApproximation

variable {G : Type} [Group G]

/- Boundary closedness transfers along isomorphisms. -/
private theorem boundary_of_equiv {D : Type} [Group D] (e : G ≃* D) (α : MulAut G)
    (he : BoundaryClosed (MulAut.congr e α)) : BoundaryClosed α := by
  intro b hb
  have hv : ∃ w, w⁻¹ * MulAut.congr e α w = e b := by
    apply he
    intro N hN hn
    obtain ⟨w, hw⟩ := hb (N.comap e.toMonoidHom)
    refine ⟨e w, QuotientGroup.eq.mpr ?_⟩
    simpa [Subgroup.mem_comap, MulAut.congr_apply] using QuotientGroup.eq.mp hw
  obtain ⟨v, hv⟩ := hv
  refine ⟨e.symm v, e.injective ?_⟩
  simpa [MulAut.congr_apply] using hv

-- In a finitely generated group every finite-index subgroup contains a normal subgroup of
-- finite index that every automorphism maps onto itself.
public theorem stable_refinement [Group.FG G] (M : Subgroup G) [M.FiniteIndex] :
    ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ K ≤ M ∧
      ∀ (β : MulAut G) z, z ∈ K ↔ β z ∈ K := by
  obtain ⟨K, hn, hf, hle, hi⟩ := exists_core M
  refine ⟨K, hn, hf, hle, fun β z => ⟨hi β z, fun h => ?_⟩⟩
  simpa using hi β⁻¹ _ h

-- The product `b * α b * ⋯ * (α ^ (n - 1)) b`.
@[expose, nolint docBlame] public def orbitProd (α : MulAut G) (b : G) : ℕ → G
  | 0 => 1
  | n + 1 => b * α (orbitProd α b n)

-- The powers of an inner twist of `α` are inner twists of the powers of `α`.
public theorem twist_power_eq (α : MulAut G) (x : G) (m : ℕ) :
    (MulAut.conj x * α) ^ m = MulAut.conj (orbitProd α x m) * α ^ m := by
  induction m with
  | zero => simp [orbitProd]
  | succ j ih =>
    rw [pow_succ', ih, orbitProd, pow_succ']
    apply MulEquiv.ext
    intro y
    simp [MulAut.conj_apply, mul_assoc]

-- An orbit product with its last factor split off.
public theorem orbitProd_rotate (α : MulAut G) (b : G) (n : ℕ) :
    orbitProd α b (n + 1) = orbitProd α b n * (α ^ n) b := by
  induction n with
  | zero => simp [orbitProd]
  | succ n ih =>
    rw [orbitProd, ih, map_mul, ← mul_assoc, ← orbitProd, pow_succ', MulAut.mul_apply]
    exact congrArg (· * α ((α ^ n) b)) ih

-- The orbit product of `w⁻¹ * α w` telescopes.
public theorem orbitProd_boundary (α : MulAut G) (w : G) (n : ℕ) :
    orbitProd α (w⁻¹ * α w) n = w⁻¹ * (α ^ n) w := by
  induction n with
  | zero => simp [orbitProd]
  | succ n ih => simp [orbitProd, ih, pow_succ', mul_assoc]

-- Orbit products respect congruence modulo a normal subgroup that `α` preserves.
public theorem orbitProd_mod {α : MulAut G} {b c : G} (K : Subgroup G) [K.Normal]
    (hi : ∀ x ∈ K, α x ∈ K) (h : QuotientGroup.mk' K b = QuotientGroup.mk' K c) (n : ℕ) :
    QuotientGroup.mk' K (orbitProd α b n) = QuotientGroup.mk' K (orbitProd α c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbitProd, orbitProd, map_mul, map_mul, h]
    congr 1
    exact QuotientGroup.eq.mpr (by simpa using hi _ (QuotientGroup.eq.mp ih))

-- In a free group of finite rank, an approximation for `α` at `b` gives one for `α ^ d` at
-- the orbit product of `b`.
public theorem approx_power {ι : Type} [Finite ι] {α : MulAut (FreeGroup ι)} {b : FreeGroup ι}
    (h : Approximates α b) (d : ℕ) : Approximates (α ^ d) (orbitProd α b d) := by
  intro N hn hf
  obtain ⟨K, _, _, hle, hi⟩ := exists_core N
  obtain ⟨w, hw⟩ := h K
  have he := orbitProd_mod K (hi α) hw d
  rw [orbitProd_boundary] at he
  exact ⟨w, QuotientGroup.eq.mpr (hle (QuotientGroup.eq.mp he))⟩

-- Approximation is invariant under twisted conjugation.
public theorem approx_translate {α : MulAut G} {b : G} (h : Approximates α b) (g : G) :
    Approximates α (g * b * (α g)⁻¹) := by
  intro N hn hf
  obtain ⟨w, hw⟩ := h N
  refine ⟨w * g⁻¹, ?_⟩
  rw [map_mul (QuotientGroup.mk' N) (g * b), map_mul (QuotientGroup.mk' N) g, ← hw]
  simp [mul_assoc]

-- The orbit product of a twisted conjugate.
public theorem orbitProd_translate (α : MulAut G) (b g : G) (n : ℕ) :
    orbitProd α (g * b * (α g)⁻¹) n = g * orbitProd α b n * ((α ^ n) g)⁻¹ := by
  induction n with
  | zero => simp [orbitProd]
  | succ n ih =>
    rw [orbitProd, ih, orbitProd]
    simp [pow_succ', mul_assoc]

-- An automorphism restricts to an automorphism of any subgroup it maps onto itself.
public theorem restrict_aut (α : MulAut G) (H : Subgroup G)
    (hi : ∀ x, x ∈ H ↔ α x ∈ H) : ∃ γ : MulAut H, ∀ x : H, (γ x).val = α x.val := by
  have he : H.map α.toMonoidHom = H := by
    ext x
    obtain ⟨y, rfl⟩ := α.surjective x
    exact (Subgroup.mem_map_iff_mem α.injective).trans (hi y)
  exact ⟨(α.subgroupMap H).trans (MulEquiv.subgroupCongr he), fun _ => rfl⟩

-- Restriction to a subgroup is compatible with powers.
public theorem restrict_pow {α : MulAut G} {H : Subgroup G} {γ : MulAut H}
    (hγ : ∀ x : H, (γ x).val = α x.val) (n : ℕ) (x : H) :
    ((γ ^ n) x).val = (α ^ n) x.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, hγ, ih]

end BoundaryApproximation

section Lifting

variable {G : Type} [Group G]

-- Congruence modulo a normal subgroup `K` descends on `H` to congruence modulo any normal
-- subgroup `N` of `H` containing the intersection of `K` with `H`.
public theorem mk_subgroup {ι : Type} {H : Subgroup (FreeGroup ι)} {N : Subgroup H} [N.Normal]
    {K : Subgroup (FreeGroup ι)} [K.Normal] (h : ∀ x : H, x.val ∈ K → x ∈ N)
    {x y : H} (he : QuotientGroup.mk' K x.val = QuotientGroup.mk' K y.val) :
    QuotientGroup.mk' N x = QuotientGroup.mk' N y :=
  QuotientGroup.eq.mpr (h _ (QuotientGroup.eq.mp he))

-- Automorphisms respect congruence modulo a normal subgroup that every automorphism preserves.
public theorem stable_mk (K : Subgroup G) [K.Normal]
    (hi : ∀ (α : MulAut G) w, w ∈ K → α w ∈ K) (β : MulAut G) {x y : G}
    (he : QuotientGroup.mk' K x = QuotientGroup.mk' K y) :
    QuotientGroup.mk' K (β x) = QuotientGroup.mk' K (β y) :=
  QuotientGroup.eq.mpr (by simpa using hi β _ (QuotientGroup.eq.mp he))

end Lifting

section FiniteOrder

private theorem boundary_of_inner_power {n : ℕ} (α : MulAut (FreeGroup (Fin n)))
    {m : ℕ} (hm : 0 < m) {c : FreeGroup (Fin n)} (ha : α ^ m = MulAut.conj c) :
    BoundaryClosed α := by
  intro b hb
  let t : FreeGroup (Fin n) ⋊[zpowersHom (MulAut (FreeGroup (Fin n))) α] Multiplicative ℤ :=
    inr (ofAdd (1 : ℤ))
  have hc : IsConj t (inl b * t) := by
    apply FreeGroup.isConjugacySeparable_semidirectProduct_of_pow_eq_conj α hm ha
    intro N hN hf
    obtain ⟨w, hw⟩ := hb (N.comap inl)
    refine ⟨inl w⁻¹, ?_⟩
    have he : t * inl w = inl (α w) * t := by
      refine SemidirectProduct.ext ?_ ?_ <;> simp [t, zpowersHom_apply]
    have h : inl w⁻¹ * t * (inl w⁻¹)⁻¹ * (inl b * t)⁻¹ = inl (w⁻¹ * α w / b) := by
      rw [map_inv, inv_inv, mul_assoc (inl w)⁻¹, he, mul_inv_rev, map_div, map_mul, map_inv,
        div_eq_mul_inv]
      group
    rw [h]
    exact (QuotientGroup.eq_iff_div_mem (N := N.comap inl)).mp hw
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  refine ⟨g.left⁻¹, ?_⟩
  have h : g.left = b * α g.left := by
    simpa [t, zpowersHom_apply] using congrArg SemidirectProduct.left (mul_inv_eq_iff_eq_mul.mp hg)
  rw [inv_inv, map_inv, mul_inv_eq_iff_eq_mul]
  exact h

-- An automorphism of a finitely generated free group is boundary closed if some positive
-- power is inner.
public theorem periodic_free_subgroup {G : Type} [Group G] [Group.FG G] [IsFreeGroup G]
    (γ : MulAut G) (m : ℕ) (hm : 0 < m) (c : G) (ha : γ ^ m = MulAut.conj c) :
    BoundaryClosed γ := by
  obtain ⟨n, ⟨f⟩⟩ := exists_basis G
  let e := f.symm
  apply boundary_of_equiv e γ
  apply boundary_of_inner_power _ hm (c := e c)
  rw [← map_pow, ha]
  ext w
  simp [MulAut.congr_apply, MulAut.conj_apply]

end FiniteOrder

end MathlibExt.GroupTheory.FreeByCyclic.Internal
