/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeByCyclic.TwistedConjugacy
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier
import MathlibExt.GroupTheory.FreeByCyclic.TwistedResidues
import MathlibExt.GroupTheory.FreeGroup.Automorphism.Triangular
import MathlibExt.GroupTheory.FreeGroup.FreeByFinite
import MathlibExt.GroupTheory.FreeGroup.SubgroupProduct

/-!
# Conjugacy separability from a triangular cover

A triangular automorphism of a free group of finite rank is built one stage at a time by signed
extensions. Detection of twisted conjugacy with a prescribed residue passes to each stage,
including for integral powers. Separability of products of finitely generated subgroups transfers
this property to finitely generated groups that are equivariantly embedded. To descend from a
positive power, a telescoping product reduces the problem to an automorphism of finite order on a
fixed subgroup. The resulting closedness of twisted classes gives conjugacy separability of the
semidirect product.
-/

namespace MathlibExt.GroupTheory.FreeByCyclic.Internal

open Extension
open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal
open MathlibExt.GroupTheory.FreeByFinite.Internal

section Transport

variable {A : Type} [Group A]

/- Detection with prescribed residues transfers along isomorphisms. -/
private theorem control_equiv {B : Type} [Group B] (e : A ≃* B) (α : MulAut A) (h : Control α) :
    Control (MulAut.congr e α) := by
  let β := MulAut.congr e α
  have he : ∀ w, e (α w) = β (e w) := by simp [β, MulAut.congr_apply]
  intro x y D _ _ π a ha
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  have hs : ∀ w, e.symm (β w) = α (e.symm w) := by simp [β, MulAut.congr_apply]
  have h' := ha.project e.symm.toMonoidHom hs (π.comp e.toMonoidHom) (by simp)
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h'
  obtain ⟨w, hw, hw'⟩ := h _ _ _ _ _ h'
  refine ⟨e w, hw, ?_⟩
  simpa only [twist_apply, map_mul, map_inv, he] using congrArg e hw'

/- Detection with prescribed residues passes to inner twists. -/
private theorem control_inner (α : MulAut A) (h : Control α) (c : A) :
    Control (MulAut.conj c * α) := by
  have he : ∀ u x : A, twist α u (x * c) = twist (MulAut.conj c * α) u x * c := by
    intro u x
    simp [twist_apply, MulAut.conj_apply, mul_assoc]
  intro x y D _ _ π a ha
  have hh : Matches α (x * c) (y * c) π a := by
    intro N _ _
    obtain ⟨w, hw, hw'⟩ := ha N
    exact ⟨w, hw, by rw [he, map_mul, map_mul, hw']⟩
  obtain ⟨w, hw, hw'⟩ := h _ _ _ _ _ hh
  rw [he, mul_left_inj] at hw'
  exact ⟨w, hw, hw'⟩

end Transport

private theorem approximate_coset {G : Type} [Group G] (K : Subgroup G) [K.Normal]
    [K.FiniteIndex] {α : MulAut G} {b : G} (h : Approximates α b) :
    ∃ a : G, ∀ N : Subgroup G, ∀ [N.Normal] [N.FiniteIndex], ∃ w : G,
      QuotientGroup.mk' K w = QuotientGroup.mk' K a ∧
      QuotientGroup.mk' N (w⁻¹ * α w) = QuotientGroup.mk' N b := by
  have hm : Matches α 1 b (1 : G →* G) 1 := by
    intro N _ _
    obtain ⟨w, hw⟩ := h N
    exact ⟨w, rfl, by rwa [twist_apply, mul_one]⟩
  obtain ⟨a, _, ha⟩ := hm.lift_residue K
  exact ⟨a, by simpa only [Matches, twist_apply, mul_one] using ha⟩

section Powers

variable {ι : Type} [Finite ι] (α : MulAut (FreeGroup ι)) {d : ℕ}

private theorem approximate_fixed_control (h : ControlAt (α ^ d) 1)
    (b : FreeGroup ι) (hb : Approximates α b) (hd : orbitProd α b d = 1)
    (M : Subgroup (FreeGroup ι)) [M.Normal] [M.FiniteIndex] :
    ∃ w, (α ^ d) w = w ∧ QuotientGroup.mk' M (w⁻¹ * α w) = QuotientGroup.mk' M b := by
  obtain ⟨K, _, _, hKM, hi⟩ := exists_core M
  obtain ⟨a, ha⟩ := approximate_coset K hb
  have hh : Matches (α ^ d) 1 1 (QuotientGroup.mk' K) (QuotientGroup.mk' K a) := by
    intro N hN hf
    obtain ⟨J, _, _, hJ, hji⟩ := exists_core N
    obtain ⟨w, hw, hw'⟩ := ha J
    have he := orbitProd_mod J (hji α) hw' d
    rw [orbitProd_boundary, hd] at he
    refine ⟨w, hw, ?_⟩
    rw [twist_apply, mul_one]
    exact QuotientGroup.eq.mpr (hJ (QuotientGroup.eq.mp he))
  obtain ⟨v, hv', hv⟩ := h _ _ _ _ hh
  rw [twist_apply, mul_one, inv_mul_eq_one] at hv
  obtain ⟨w, hw, hw'⟩ := ha K
  have he := hv'.trans hw.symm
  have hc : QuotientGroup.mk' K (v⁻¹ * α v) = QuotientGroup.mk' K b := by
    rw [← hw', map_mul, map_mul, map_inv, map_inv, he, stable_mk K hi α he]
  exact ⟨v, hv.symm, QuotientGroup.eq.mpr (hKM (QuotientGroup.eq.mp hc))⟩

private theorem solve_norm_one (hd : 0 < d) (h : ControlAt (α ^ d) 1)
    (b : FreeGroup ι) (hb : Approximates α b) (hn : orbitProd α b d = 1) :
    ∃ w, w⁻¹ * α w = b := by
  let H := fixedSub (α ^ d)
  have : Group.FG H := fixed_fg _
  have hi : ∀ x, x ∈ H ↔ α x ∈ H := by
    intro x
    change (α ^ d) x = x ↔ (α ^ d) (α x) = α x
    rw [← MulAut.mul_apply, ← (Commute.self_pow α d).eq, MulAut.mul_apply, α.injective.eq_iff]
  obtain ⟨γ, hγ⟩ := restrict_aut α H hi
  have hg : γ ^ d = 1 := by
    ext x
    rw [restrict_pow hγ]
    exact x.property
  have hγ' := periodic_free_subgroup γ d hd 1 (by rw [hg, map_one])
  have hb' : b ∈ H := by
    have he := orbitProd_rotate α b d
    rw [orbitProd, hn, map_one, one_mul, mul_one] at he
    exact he.symm
  have hc : Approximates γ ⟨_, hb'⟩ := by
    intro N hN hf
    obtain ⟨K, _, hK⟩ := exists_trace_le H N
    obtain ⟨w, hw, hw'⟩ := approximate_fixed_control α h b hb hn K.normalCore
    refine ⟨⟨w, hw⟩, mk_subgroup (K := K.normalCore) (fun x hx => hK x (K.normalCore_le hx)) ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hγ]
    exact hw'
  obtain ⟨w, hw⟩ := hγ' _ hc
  refine ⟨w.val, ?_⟩
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, hγ] using congrArg Subtype.val hw

/- An automorphism that has control at the trivial element is boundary closed. -/
private theorem boundary_of_control_one {G : Type} [Group G] {γ : MulAut G} (h : ControlAt γ 1) :
    BoundaryClosed γ := by
  intro b hb
  obtain ⟨a, ha⟩ := approximate_coset ⊤ hb
  obtain ⟨w, _, hw⟩ := h b _ (QuotientGroup.mk' ⊤) (QuotientGroup.mk' ⊤ a)
    (by simpa only [Matches, twist_apply, mul_one] using ha)
  exact ⟨w, by rwa [twist_apply, mul_one] at hw⟩

-- For an automorphism `α` of a free group of finite rank, control at `1` for a positive
-- power of `α` implies that `α` is boundary closed.
private theorem boundary_root_at (hd : 0 < d) (h : ControlAt (α ^ d) 1) : BoundaryClosed α := by
  intro b hb
  have hβ := boundary_of_control_one h
  obtain ⟨g, hg⟩ := hβ _ (approx_power hb d)
  -- Translating the target by `g` makes its orbit product trivial.
  have he : orbitProd α (g * b * (α g)⁻¹) d = 1 := by
    rw [orbitProd_translate, ← hg]
    group
  obtain ⟨w, hw⟩ := solve_norm_one α hd h _ (approx_translate hb g) he
  exact ⟨w * g, by
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc w⁻¹, hw]
    group⟩

end Powers

section DoubleClosure

variable {ι : Type}

/- The product of two finitely generated subgroups of a free group is closed in the profinite
topology. -/
private theorem double_closed (H K : Subgroup (FreeGroup ι)) [Group.FG H] [Group.FG K]
    (x : FreeGroup ι) (h : ∀ M : Subgroup (FreeGroup ι), ∀ [M.Normal] [M.FiniteIndex],
      ∃ a ∈ H, ∃ b ∈ K, QuotientGroup.mk' M (a * b) = QuotientGroup.mk' M x) :
    ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  by_contra hx
  obtain ⟨Q, _, _, q, hq⟩ := FreeGroup.exists_finite_monoidHom_notMem_image_mul H K (x := x)
    (fun ⟨a, ha, b, hb, he⟩ => hx ⟨a, ha, b, hb, he⟩)
  obtain ⟨a, ha, b, hb, he⟩ := h q.ker
  refine hq ⟨a * b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
  have := MonoidHom.mem_ker.mp (QuotientGroup.eq.mp he)
  rwa [map_mul, map_inv, inv_mul_eq_one] at this

end DoubleClosure

section Inherit

variable {G : Type} [Group G] [Group.FG G]

omit [Group.FG G] in
private theorem approximate_image {ι : Type} (j : G →* FreeGroup ι)
    (α : MulAut G) (β : MulAut (FreeGroup ι)) (he : ∀ x, j (α x) = β (j x))
    (b : G) (h : Approximates α b) (K : Subgroup (FreeGroup ι)) [K.Normal] [K.FiniteIndex] :
    ∃ a, Matches β 1 (j b) (QuotientGroup.mk' K) (QuotientGroup.mk' K (j a)) := by
  obtain ⟨a, ha⟩ := approximate_coset (K.comap j) h
  refine ⟨a, fun N hn hf => ?_⟩
  obtain ⟨w, hw, hw'⟩ := ha (N.comap j)
  refine ⟨j w, QuotientGroup.eq.mpr ?_, QuotientGroup.eq.mpr ?_⟩
  · simpa [Subgroup.mem_comap] using QuotientGroup.eq.mp hw
  · simpa [Subgroup.mem_comap, he, twist_apply] using QuotientGroup.eq.mp hw'

private theorem boundary_inherit {ι : Type} [Finite ι] (j : G →* FreeGroup ι)
    (hj : Function.Injective j) (α : MulAut G) (β : MulAut (FreeGroup ι))
    (he : ∀ x, j (α x) = β (j x))
    (hs : Control β) : BoundaryClosed α := by
  intro b hb
  have hfg := fixed_fg β
  have hsol : ∀ K : Subgroup (FreeGroup ι), ∀ [K.Normal] [K.FiniteIndex],
      ∃ w a, QuotientGroup.mk' K w = QuotientGroup.mk' K (j a) ∧ w⁻¹ * β w = j b := by
    intro K hk hf
    obtain ⟨a, ha⟩ := approximate_image j α β he b hb K
    obtain ⟨w, hw, hw'⟩ := hs _ _ _ _ _ ha
    exact ⟨w, a, hw, by simpa only [twist_apply, mul_one] using hw'⟩
  obtain ⟨v, _, _, hv⟩ := hsol ⊤
  -- All solutions differ on the left by a fixed element. Find one in the image of `j`.
  have hx : ∃ a ∈ fixedSub β, ∃ z ∈ j.range, a * z = v := by
    apply double_closed
    intro K hk hf
    obtain ⟨w, a, hw, hw'⟩ := hsol K
    refine ⟨v * w⁻¹, ?_, j a, ⟨a, rfl⟩, ?_⟩
    · change β (v * w⁻¹) = v * w⁻¹
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul.mp hv, inv_mul_eq_iff_eq_mul.mp hw']
      group
    · rw [map_mul, ← hw, ← map_mul, inv_mul_cancel_right]
  obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hx
  change β a = a at ha
  refine ⟨z, hj ?_⟩
  simpa only [map_mul, map_inv, he, ha, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hv

end Inherit

section SubControl

variable {G : Type} [Group G] [Group.FG G] {ι : Type} [Finite ι]

private theorem inherit_control (j : G →* FreeGroup ι)
    (hj : Function.Injective j) (α : MulAut G) (β : MulAut (FreeGroup ι))
    (he : ∀ x, j (α x) = β (j x))
    (hs : Control β) : Control α := by
  intro x y D _ _ π a ha
  obtain ⟨K, _, _, hk, hi⟩ := stable_refinement π.ker
  let τ := MulAut.conj x * α
  obtain ⟨γ, hγ⟩ := restrict_aut τ K (hi τ)
  apply control_restrict α x π K hk γ hγ _ y a ha
  apply boundary_inherit (j.comp K.subtype) (hj.comp K.subtype_injective) γ
    (MulAut.conj (j x) * β) _ (control_inner _ hs _)
  intro w
  change j (γ w).val = _
  rw [hγ]
  simp [τ, MulAut.conj_apply, he]

end SubControl

section FilteredPowers

variable {G : Type} [Group G]

/- Regard the top generators as new letters in a signed extension of the lower stages. -/
private theorem control_basis {A I : Type} [Group A] [Group.FG A] [IsFreeGroup A] [Finite I]
    {ψ : MulAut A} (hψ : ∀ i : ℤ, Control (ψ ^ i)) {φ : MulAut G} (j : A →* G)
    (he : ∀ w, j (ψ w) = φ (j w)) (g : I → G) (L R : I → A)
    (hg : ∀ i, φ (g i) = j (L i) * g i * j (R i))
    (hgen : Function.Bijective (lift j g)) : ∀ i : ℤ, Control (φ ^ i) := by
  let e := MulEquiv.ofBijective (lift j g) hgen
  let f (s : I × Bool) := if s.2 then L s.1 else (R s.1)⁻¹
  let α := signedAut ψ f
  have hs := signedAut_spec ψ f
  have hh : (lift j g).comp α.toMonoidHom = φ.toMonoidHom.comp (lift j g) := by
    apply hom_ext
    · intro a
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, α,
        hs.1, lift_base, he]
    · intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, α, hs.2, map_mul, map_inv,
        lift_base, lift_letter, hg]
      simp [f]
  have hc : MulAut.congr e α = φ := by
    apply MulEquiv.ext
    intro x
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]
    exact DFunLike.congr_fun hh w
  intro i
  rw [← hc, ← map_zpow]
  obtain ⟨D, hD⟩ := signed_zpow ψ f i
  exact control_equiv e _ (signed_control hD (hψ i))

private theorem partition_basis {Y : Type} (S : Set Y) :
    Function.Bijective (lift (FreeGroup.map (fun x : S => x.val))
      (fun t : (↑Sᶜ : Type) => FreeGroup.of t.val)) := by
  classical
  let T := Sᶜ
  let j : FreeGroup S →* FreeGroup Y := FreeGroup.map fun x : S => x.val
  let g : T → FreeGroup Y := fun t => FreeGroup.of t.val
  let f : FreeGroup Y →* Extension (FreeGroup S) T := FreeGroup.lift fun y =>
    if h : y ∈ S then base T (FreeGroup.of (⟨y, h⟩ : S))
    else letter (FreeGroup S) ((⟨y, h⟩ : T), true)
  have h1 : f.comp (lift j g) = MonoidHom.id _ := by
    apply hom_ext
    · have hh : f.comp j = base T := by
        apply FreeGroup.ext_hom
        intro i
        simp [j, f, i.property]
      intro a
      rw [MonoidHom.comp_apply, lift_base]
      exact DFunLike.congr_fun hh _
    · intro i
      have hi : i.val ∉ S := i.property
      simp [lift_letter, f, g, hi]
  have h2 : (lift j g).comp f = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro y
    by_cases h : y ∈ S <;> simp [f, h, lift_base, lift_letter, j, g]
  exact ⟨Function.LeftInverse.injective (g := f) (fun w => DFunLike.congr_fun h1 w),
    Function.RightInverse.surjective (g := f) (fun w => DFunLike.congr_fun h2 w)⟩

-- On a free group of finite rank, every integral power of a triangular automorphism detects
-- twisted conjugacy with prescribed residues.
private theorem control_of_filtered {X : Type} [Finite X]
    (φ : MulAut (FreeGroup X)) (r : X → ℕ) (hf : Filtered FreeGroup.of r φ.toMonoidHom) :
    ∀ i : ℤ, Control (φ ^ i) := by
  classical
  obtain ⟨m, hm⟩ := (Set.finite_range r).bddAbove
  suffices ∀ m : ℕ, ∀ (X : Type) [Finite X] (φ : MulAut (FreeGroup X)) (r : X → ℕ),
      (∀ i, r i < m) → Filtered FreeGroup.of r φ.toMonoidHom → ∀ i : ℤ, Control (φ ^ i) by
    exact this (m + 1) X φ r (fun i => Nat.lt_succ_of_le (hm ⟨i, rfl⟩)) hf
  clear hf hm r φ m
  intro m
  induction m with
  | zero =>
    intro Y _ ψ r h _ j
    apply periodic_control (ψ ^ j) ⊤ Nat.one_pos
    rw [pow_one]
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro i
    exact (Nat.not_lt_zero _ (h i)).elim
  | succ m ih =>
    intro Y _ ψ r h hf
    -- Split off the generators of highest stage. `p` kills them and retracts onto `S`.
    let S := {i | r i < m}
    let T := {i | ¬r i < m}
    let j : FreeGroup S →* FreeGroup Y := FreeGroup.map (fun x : S => x.val)
    let p : FreeGroup Y →* FreeGroup S := FreeGroup.lift fun y =>
      if hy : r y < m then FreeGroup.of ⟨y, hy⟩ else 1
    have hj : ∀ x, p (j x) = x := by
      have he : p.comp j = MonoidHom.id _ := by
        apply FreeGroup.ext_hom
        intro i
        simp [j, p, show r i.val < m from i.property]
      exact DFunLike.congr_fun he
    have hji : Function.Injective j := Function.LeftInverse.injective hj
    have mem : ∀ y : Y, ∃ a b : FreeGroup S,
        ψ (FreeGroup.of y) = j a * FreeGroup.of y * j b ∧
        a ∈ stage FreeGroup.of {z : S | r z.val < r y} ∧
        b ∈ stage FreeGroup.of {z : S | r z.val < r y} := by
      intro y
      obtain ⟨a, ha, b, hb, he⟩ := hf y
      have lower (v : FreeGroup Y) (hv : v ∈ stage FreeGroup.of {z | r z < r y}) :
          j (p v) = v ∧ p v ∈ stage FreeGroup.of {z : S | r z.val < r y} := by
        induction hv using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨z, hz, rfl⟩ := hx
          change r z < r y at hz
          have hl : r z < m := by have := h y; omega
          simp only [p, FreeGroup.lift_apply_of, dite_eq_left hl]
          exact ⟨FreeGroup.map.of, Subgroup.subset_closure ⟨⟨z, hl⟩, hz, rfl⟩⟩
        | one => simp
        | mul x y _ _ hx hy =>
          rw [map_mul, map_mul, hx.1, hy.1]
          exact ⟨rfl, Subgroup.mul_mem _ hx.2 hy.2⟩
        | inv x _ hx => rw [map_inv, map_inv, hx.1]; exact ⟨rfl, Subgroup.inv_mem _ hx.2⟩
      obtain ⟨ha', ha''⟩ := lower a ha
      obtain ⟨hb', hb''⟩ := lower b hb
      exact ⟨p a, p b, by rw [ha', hb']; exact he, ha'', hb''⟩
    choose a b he hmem using mem
    let f := (p.comp ψ.toMonoidHom).comp j
    have heq : ∀ x, j (f x) = ψ (j x) := by
      have ho : j.comp f = ψ.toMonoidHom.comp j := by
        apply FreeGroup.ext_hom
        intro i
        have h0 : j (FreeGroup.of i) = FreeGroup.of i.val := FreeGroup.map.of
        simp only [MonoidHom.comp_apply, f, MulEquiv.coe_toMonoidHom, h0, he i.val, map_mul,
          hj, show p (FreeGroup.of i.val) = FreeGroup.of i by rw [← h0, hj]]
      exact DFunLike.congr_fun ho
    have hf' : Filtered FreeGroup.of (fun z : S => r z.val) f := by
      intro i
      refine ⟨a i, (hmem i).1, b i, (hmem i).2, hji ?_⟩
      rw [heq, map_mul, map_mul, show j (FreeGroup.of i) = FreeGroup.of i.val from FreeGroup.map.of]
      exact he i
    have hsur := filtered_surjective f _ hf'
    let β := MulEquiv.ofBijective f ⟨fun u v h => hji (ψ.injective
      ((heq u).symm.trans ((congrArg j h).trans (heq v)))), hsur⟩
    have hs := ih S β (fun z => r z.val) (fun z => z.property) hf'
    exact control_basis hs j heq (fun t : T => FreeGroup.of t.val)
      (fun t => a t.val) (fun t => b t.val) (fun t => he t.val) (partition_basis S)

end FilteredPowers

/- A triangular cover of `φ` gives detection with prescribed residues for all its powers. -/
private theorem cover_control {ι : Type} [Finite ι] {φ : MulAut (FreeGroup ι)}
    (h : TriangularCover φ) (i : ℤ) : Control (φ ^ i) := by
  obtain ⟨S, _, r, α, ha, j, hj, he⟩ := h
  exact inherit_control j hj _ _ (power_equivariant j he i) (control_of_filtered α r ha i)

/- If a positive power of `φ` has a triangular cover, all inner twists of all integral powers of
`φ` are boundary closed. -/
private theorem cover_boundary {ι : Type} [Finite ι] {φ : MulAut (FreeGroup ι)} {d : ℕ}
    (hd : 0 < d) (h : TriangularCover (φ ^ d)) (x : FreeGroup ι) (i : ℤ) :
    BoundaryClosed (MulAut.conj x * φ ^ i) := by
  apply boundary_root_at _ hd
  suffices Control ((MulAut.conj x * φ ^ i) ^ d) from this 1
  rw [twist_power_eq]
  apply control_inner
  rw [← zpow_natCast (φ ^ i) d, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast]
  exact cover_control h i

end MathlibExt.GroupTheory.FreeByCyclic.Internal

open MathlibExt.GroupTheory.KourovkaNotebookShared
open MathlibExt.GroupTheory.FreeByCyclic.Internal
open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal in
/-- **Conjugacy separability of mapping tori of finite-rank free groups when a positive power of
the automorphism has a triangular cover.** Let $F$ be a free group of finite rank and $\varphi$
an automorphism of $F$. Suppose that for some positive
integer $d$ there are a finite set $S$, a function $r:S\to \mathbb N$, an automorphism $\alpha$
of the free group $F(S)$ and an injective homomorphism $j:F\to F(S)$ satisfying $j \circ
\varphi^d=\alpha \circ j$. For each basis element $s$ of $F(S)$, suppose that $\alpha(s)=u s v$,
where $u$ and $v$ lie in the subgroup generated by the $t\in S$ with $r(t)<r(s)$.

Let $G=F \rtimes_\varphi \mathbb Z$, where the generator $1$ of $\mathbb Z$ acts by $\varphi$.
If two elements of $G$ have conjugate images in $G/N$ for every finite-index normal subgroup $N$
of $G$, then they are conjugate in $G$. The rank of $F$ may be zero and $S$ may be empty.

See also F. Dahmani, S. Hughes, M. Kudlinska and N. Touikan,
arXiv:2509.22346v2 (2026) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.isConjugacySeparable_semidirectProduct_of_triangular
    {ι S : Type} [Finite ι] [Finite S] (φ : MulAut (FreeGroup ι)) {d : ℕ} (hd : 0 < d)
    (r : S → ℕ) (α : MulAut (FreeGroup S))
    (hα : ∀ s : S, let H := Subgroup.closure (FreeGroup.of '' {t | r t < r s})
      ∃ u ∈ H, ∃ v ∈ H, α (FreeGroup.of s) = u * FreeGroup.of s * v)
    (j : FreeGroup ι →* FreeGroup S) (hj : Function.Injective j)
    (he : ∀ w, j ((φ ^ d) w) = α (j w)) :
    IsConjugacySeparable
      (FreeGroup ι ⋊[zpowersHom (MulAut (FreeGroup ι)) φ] Multiplicative ℤ) := by
  have hc : TriangularCover (φ ^ d) := ⟨S, inferInstance, r, α, hα, j, hj, he⟩
  apply FreeGroup.isConjugacySeparable_semidirectProduct_of_twisted
  intro k _ x y h
  -- The boundary at `w⁻¹` for the inner twist is `w * x * (φ ^ k) w⁻¹ * x⁻¹`.
  have hb := cover_boundary hd hc x k
  obtain ⟨w, hw⟩ := hb (y * x⁻¹) (by
    intro N hn hf
    obtain ⟨v, hv⟩ := h N hn hf
    refine ⟨v⁻¹, ?_⟩
    have heq : QuotientGroup.mk' N (v * x * ((φ ^ k) v)⁻¹) = QuotientGroup.mk' N y :=
      (QuotientGroup.eq_iff_div_mem (N := N)).mpr (by simpa [div_eq_mul_inv] using hv)
    rw [inv_inv, MulAut.mul_apply, MulAut.conj_apply, _root_.map_inv, ← mul_assoc, ← mul_assoc,
      _root_.map_mul (QuotientGroup.mk' N) (_ * _ * _), heq,
      _root_.map_mul (QuotientGroup.mk' N) y])
  rw [MulAut.mul_apply, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, mul_left_inj] at hw
  exact ⟨w⁻¹, by rw [_root_.map_inv, inv_inv, hw]⟩
