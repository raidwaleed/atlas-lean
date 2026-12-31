/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.DualHochschildForms
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.LinearAlgebra.Alternating.Wedge
import MathlibExt.RingTheory.Kaehler.DeRham
import MathlibExt.RingTheory.Kaehler.HochschildPresentation
import MathlibExt.Data.Fin.CyclicTupleCoordinates

/-!
# The normalized dual HKR map on cohomology

For a commutative algebra `A` over a field `k`, the normalized cochain of a functional on Kähler
`n`-forms is a cocycle. If `k` has characteristic zero, the induced map to `HHⁿ(A, A*)` is
injective in every degree.

Over any field, the induced map is surjective in degree `n` if and only if every bar `n`-cycle
sent to zero by the normalized map to forms is a boundary. In degrees zero and one the map is
always surjective. None of these results requires smoothness.

## References

* [G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*
  (pp. 383–408)][hochschild1962differential] (not read; unverified).
* [J.-L. Loday, *Cyclic Homology* (§3.4)][Loday1998Cyclic] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.RingTheory.DualHochschildForms

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

private theorem differentialWedge_contractNth {n : ℕ} (x : Fin (n + 1) → A) (i : Fin n) :
    differentialWedge k A n (Fin.contractNth i.castSucc (· * ·) x) =
      x i.castSucc • differentialWedge k A n (i.castSucc.removeNth x) +
      x i.succ • differentialWedge k A n (i.succ.removeNth x) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let d := KaehlerDifferential.D k A
    let w := (exteriorPower.ιMulti (M := KaehlerDifferential k A) A (m + 1)).toMultilinearMap
    let y := i.succ.removeNth x
    change w (d ∘ Fin.contractNth i.castSucc (· * ·) x) =
      x i.castSucc • w (d ∘ i.castSucc.removeNth x) + x i.succ • w (d ∘ y)
    have hy : y i = x i.castSucc := by simp [y, Fin.removeNth, Fin.succAbove_succ_self]
    have hleft : Function.update y i (x i.succ) = i.castSucc.removeNth x :=
      Fin.update_removeNth_succ_eq_removeNth_castSucc i x
    rw [Fin.contractNth_castSucc_eq_update_removeNth_succ]
    change w (d ∘ Function.update y i _) = _
    rw [Function.comp_update, Derivation.leibniz, w.map_update_add, w.map_update_smul,
      w.map_update_smul, ← Function.comp_update, hleft, ← hy, ← Function.comp_update,
      Function.update_eq_self]
    rfl

private theorem cancel_adjacent {M : Type*} [AddCommGroup M] {n : ℕ} (v : Fin (n + 1) → M) :
    v 0 + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • (v i.castSucc + v i.succ)) +
      (-1 : ℤ) ^ (n + 1) • v (Fin.last n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih fun i ↦ v i.castSucc
    simp only [Fin.sum_univ_castSucc, pow_succ, Fin.val_castSucc, Fin.val_last,
      Fin.succ_castSucc, Fin.succ_last, Fin.castSucc_zero] at h ⊢
    linear_combination (norm := module) h

private theorem hkrCochain_cons {n : ℕ} (ψ : Forms k A n →ₗ[k] k) (a : A) (x : Fin n → A) :
    hkrCochain k A n ψ (Fin.cons a x) =
      (n.factorial : k)⁻¹ * ψ (a • differentialWedge k A n x) := by
  rw [hkrCochain_apply]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

/-- The Leibniz rule makes the normalized dual form cochain a Hochschild cocycle. -/
theorem hkrCochain_mem_cocycles (n : ℕ) (ψ : Forms k A n →ₗ[k] k) :
    hkrCochain k A n ψ ∈ TauCeti.hochschildCocycles k A k n := by
  rw [TauCeti.mem_hochschildCocycles_iff]
  apply MultilinearMap.ext
  intro a
  let b := a 0
  let x := Fin.tail a
  let v (i : Fin (n + 1)) := (n.factorial : k)⁻¹ *
    ψ ((b * x i) • differentialWedge k A n (i.removeNth x))
  have hinter (i : Fin n) : hkrCochain k A n ψ
      (Fin.contractNth i.succ.castSucc (· * ·) (Fin.cons b x)) = v i.castSucc + v i.succ := by
    rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, hkrCochain_cons,
      differentialWedge_contractNth, smul_add, smul_smul, smul_smul, map_add, mul_add]
  rw [← Fin.cons_self_tail a, TauCeti.hochschildCoboundary_apply_eq_sum_contractNth_add,
    Fin.sum_univ_succ]
  change _ = (0 : k)
  change _ + (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • hkrCochain k A n ψ
    (Fin.contractNth i.succ.castSucc (· * ·) (Fin.cons b x))) + _ = 0
  simp_rw [hinter]
  simpa only [Fin.castSucc_zero, Fin.contractNth_zero_cons, hkrCochain_cons, Fin.cons_zero,
    Fin.cons_succ, ← Fin.succ_last, Fin.val_zero, pow_zero, one_smul, v, Fin.removeNth_zero,
    Fin.removeNth_last, mul_comm (x (Fin.last n)) b, b, x, Fin.init_def] using
    (cancel_adjacent v)

private theorem contract_swap {n : ℕ} (y : Fin (n + 1) → A) (i : Fin n) :
    Fin.contractNth i.castSucc (· * ·) (y ∘ Equiv.swap i.castSucc i.succ) =
      Fin.contractNth i.castSucc (· * ·) y := by
  funext j
  simp only [Fin.contractNth, Function.comp_apply, Equiv.swap_apply_def]
  grind

/-- In characteristic zero, for every first argument `b` and `k`-valued cochain `g`, the coboundary
of `g` alternatizes to zero in its remaining arguments. -/
private theorem alternatization_coboundary [CharZero k] {n : ℕ} (b : A)
    (g : MultilinearMap (RingHom.id k) (fun _ : Fin (n + 1) ↦ A) k) :
    MultilinearMap.alternatization ((TauCeti.hochschildCoboundary k A k n g).curryLeft b) = 0 := by
  let m (i : Fin (n + 2)) := (TauCeti.hochschildCoface k A k i g).curryLeft b
  have expand : (TauCeti.hochschildCoboundary k A k n g).curryLeft b =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • m i := by
    ext y
    simp [m]
  have hm (i : Fin n) : MultilinearMap.alternatization (m i.succ.castSucc) = 0 := by
    have hs : (m i.succ.castSucc).domDomCongr (Equiv.swap i.castSucc i.succ) =
        m i.succ.castSucc := by
      ext y
      simp only [m, MultilinearMap.domDomCongr_apply, MultilinearMap.curryLeft_apply,
        TauCeti.hochschildCoface_apply, TauCeti.hochschildFace_castSucc]
      rw [← Fin.succ_castSucc, Fin.contractNth_succ_cons, Fin.contractNth_succ_cons]
      exact congrArg (fun z ↦ g (Fin.cons b z)) (contract_swap A y i)
    have h := MultilinearMap.alternatization_domDomCongr (Equiv.swap i.castSucc i.succ)
      (m i.succ.castSucc)
    rw [hs, AlternatingMap.domDomCongr_perm, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne,
      Units.neg_smul, one_smul] at h
    ext x
    exact self_eq_neg.mp (DFunLike.congr_fun h x)
  have hr : m 0 = (m (Fin.last (n + 1))).domDomCongr (finRotate (n + 1)) := by
    refine MultilinearMap.ext fun (y : Fin (n + 1) → A) ↦ ?_
    have h₀ := TauCeti.hochschildFace_castSucc 0 (Fin.cons b y : Fin (n + 2) → A)
    rw [Fin.castSucc_zero, Fin.contractNth_zero_cons] at h₀
    simp only [m, MultilinearMap.domDomCongr_apply, MultilinearMap.curryLeft_apply,
      TauCeti.hochschildCoface_apply, TauCeti.hochschildFace_last, h₀]
    simp [Fin.tail_def, mul_comm, ← Fin.succ_last]
  rw [expand, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [map_zsmul, hm, smul_zero, Finset.sum_const_zero, add_zero]
  simp [hr, MultilinearMap.alternatization_domDomCongr, AlternatingMap.domDomCongr_perm,
    sign_finRotate, pow_succ, Units.smul_def]

/-- In characteristic zero, for every first argument `b` and `k`-linear functional `ψ` on forms,
alternatizing the normalized cochain of `ψ` in its remaining arguments `x` gives the value of `ψ`
at `b` times the wedge of the differentials of `x`. -/
private theorem alternatization_hkr [CharZero k] {n : ℕ} (x : Fin n → A) (b : A)
    (ψ : Forms k A n →ₗ[k] k) :
    MultilinearMap.alternatization ((hkrCochain k A n ψ).curryLeft b) x =
      ψ (b • differentialWedge k A n x) := by
  let w := exteriorPower.ιMulti (M := KaehlerDifferential k A) A n
  let dx := KaehlerDifferential.D k A ∘ x
  have hterm (σ : Equiv.Perm (Fin n)) : Equiv.Perm.sign σ •
      hkrCochain k A n ψ (Fin.cons b (x ∘ σ)) =
      (n.factorial : k)⁻¹ * ψ (b • differentialWedge k A n x) := by
    rw [hkrCochain_cons]
    change Equiv.Perm.sign σ • ((n.factorial : k)⁻¹ * ψ (b • w (dx ∘ σ))) =
      (n.factorial : k)⁻¹ * ψ (b • w dx)
    rw [w.map_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [MultilinearMap.alternatization_apply]
  refine (Finset.sum_congr rfl fun σ _ ↦ hterm σ).trans ?_
  simp [Fintype.card_perm, Nat.factorial_ne_zero]

/-- Antisymmetrizing a cocycle on its last `n` inputs detects every native form generator. -/
theorem hkrOnCohomology_injective [CharZero k] (n : ℕ) :
    Function.Injective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  rw [hkrOnCohomology_apply, TauCeti.hochschildCohomology.mk_eq_zero_iff] at hψ
  apply LinearMap.toAddMonoidHom_injective
  apply KaehlerDifferential.addMonoidHom_ext_ιMulti
  intro b x
  change ψ (b • differentialWedge k A n x) = 0
  rw [← alternatization_hkr]
  cases n with
  | zero =>
    have hz : hkrCochain k A 0 ψ = 0 := by
      simpa only [TauCeti.hochschildCoboundaries_zero, Submodule.mem_bot] using hψ
    simp [MultilinearMap.alternatization_apply, hz]
  | succ n =>
    obtain ⟨g, hg⟩ := TauCeti.mem_hochschildCoboundaries_succ_iff.mp hψ
    change TauCeti.hochschildCoboundary k A k n g = hkrCochain k A (n + 1) ψ at hg
    rw [← hg, alternatization_coboundary, zero_apply]

open scoped TensorProduct

/-- The Hochschild boundary on tensors, with the zero boundary below degree zero. -/
noncomputable def tensorBoundary : (n : ℕ) →
    (⨂[k] (_ : Fin (n + 1)), A) →ₗ[k] (⨂[k] (_ : Fin n), A)
  | 0 => 0
  | n + 1 => PiTensorProduct.lift (TauCeti.hochschildCoboundary k A _ n (PiTensorProduct.tprod k))

/-- The chain-to-forms comparison, normalized so that its dual is the stipulated cochain. -/
noncomputable def tensorToForms (n : ℕ) : (⨂[k] (_ : Fin (n + 1)), A) →ₗ[k] Forms k A n :=
  (n.factorial : k)⁻¹ • PiTensorProduct.lift (formGenerator k A n)

private theorem lift_hkrCochain (n : ℕ) (ψ : Forms k A n →ₗ[k] k) :
    PiTensorProduct.lift (hkrCochain k A n ψ) = (tensorToForms k A n).dualMap ψ := by
  symm
  apply PiTensorProduct.lift.unique
  intro x
  simp [tensorToForms, LinearMap.dualMap_apply, hkrCochain_apply]

private theorem lift_coboundary {n : ℕ} (g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k) : PiTensorProduct.lift (TauCeti.hochschildCoboundary k A k n g) =
      (tensorBoundary k A (n + 1)).dualMap (PiTensorProduct.lift g) := by
  symm
  apply PiTensorProduct.lift.unique
  intro x
  simp [tensorBoundary, LinearMap.dualMap_apply, TauCeti.hochschildCoboundary_apply]

section Criterion

variable {k A}

private theorem mem_cocycles_iff_lift {n : ℕ} {g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k} : g ∈ TauCeti.hochschildCocycles k A k n ↔
      PiTensorProduct.lift g ∈ LinearMap.ker (tensorBoundary k A (n + 1)).dualMap := by
  rw [TauCeti.mem_hochschildCocycles_iff, LinearMap.mem_ker, ← lift_coboundary]
  simp

private theorem mem_boundaries_iff_lift {n : ℕ} {g : MultilinearMap (RingHom.id k)
    (fun _ : Fin (n + 1) ↦ A) k} : g ∈ TauCeti.hochschildCoboundaries k A k n ↔
      PiTensorProduct.lift g ∈ LinearMap.range (tensorBoundary k A n).dualMap := by
  cases n with
  | zero =>
    have hz : (tensorBoundary k A 0).dualMap = 0 := by ext; simp [tensorBoundary]
    simp [hz]
  | succ n =>
    simp only [TauCeti.mem_hochschildCoboundaries_succ_iff, LinearMap.mem_range,
      PiTensorProduct.lift.surjective.exists, ← lift_coboundary, EmbeddingLike.apply_eq_iff_eq]

private theorem surjective_iff_representatives {n : ℕ} :
    Function.Surjective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) ↔
      ∀ g ∈ TauCeti.hochschildCocycles k A k n, ∃ ψ,
        g - hkrCochain k A n ψ ∈ TauCeti.hochschildCoboundaries k A k n := by
  refine (TauCeti.hochschildCohomology.mk_surjective k A k n).forall.trans
    (Subtype.forall.trans (forall₂_congr fun g hg ↦ exists_congr fun ψ ↦ ?_))
  rw [hkrOnCohomology_apply, eq_comm, TauCeti.hochschildCohomology.mk_eq_mk_iff]

/-- Surjectivity is equivalent to exactness on bar cycles with zero form coordinate. -/
theorem hkrOnCohomology_surjective_iff {n : ℕ} :
    Function.Surjective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) ↔
      LinearMap.ker (tensorToForms k A n) ⊓ LinearMap.ker (tensorBoundary k A n) ≤
        LinearMap.range (tensorBoundary k A (n + 1)) := by
  rw [surjective_iff_representatives, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
    Subspace.dualAnnihilator_inf_eq, ← LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  constructor
  · intro h s hs
    obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective s
    obtain ⟨ψ, hψ⟩ := h g (mem_cocycles_iff_lift.mpr hs)
    rw [mem_boundaries_iff_lift, map_sub, lift_hkrCochain] at hψ
    exact Submodule.mem_sup.mpr ⟨_, ⟨ψ, rfl⟩, _, hψ, add_sub_cancel _ _⟩
  · intro h g hg
    obtain ⟨_, ⟨ψ, rfl⟩, f, hf, he⟩ :=
      Submodule.mem_sup.mp (h (mem_cocycles_iff_lift.mp hg))
    refine ⟨ψ, mem_boundaries_iff_lift.mpr ?_⟩
    rwa [map_sub, lift_hkrCochain, ← he, add_sub_cancel_left]

end Criterion

/-- Antisymmetrization implies that the normalized form map is already onto on bar cycles. -/
theorem tensorToForms_surjective_on_cycles [CharZero k] (n : ℕ) :
    Function.Surjective
      ((tensorToForms k A n).domRestrict (LinearMap.ker (tensorBoundary k A n))) := by
  let F := (tensorToForms k A n).domRestrict (LinearMap.ker (tensorBoundary k A n))
  change Function.Surjective F
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨ψ, hψ, hz⟩ := F.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  apply hψ
  apply hkrOnCohomology_injective k A n
  rw [map_zero, hkrOnCohomology_apply, TauCeti.hochschildCohomology.mk_eq_zero_iff]
  change hkrCochain k A n ψ ∈ TauCeti.hochschildCoboundaries k A k n
  rw [mem_boundaries_iff_lift, lift_hkrCochain, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    Submodule.mem_dualAnnihilator]
  intro x hx
  exact hz (F.mem_range_self ⟨x, hx⟩)

/-- The form coordinate annihilates every bar boundary. -/
theorem tensorToForms_boundary (n : ℕ) (x) :
    tensorToForms k A n (tensorBoundary k A (n + 1) x) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro ψ
  have h := mem_cocycles_iff_lift.mp (hkrCochain_mem_cocycles k A n ψ)
  rw [LinearMap.mem_ker, lift_hkrCochain] at h
  exact LinearMap.congr_fun h x

/-- Two successive tensor boundaries compose to zero. -/
theorem tensorBoundary_boundary (n : ℕ) (x) :
    tensorBoundary k A n (tensorBoundary k A (n + 1) x) = 0 := by
  cases n with
  | zero => simp [tensorBoundary]
  | succ n =>
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro ψ
    obtain ⟨g, rfl⟩ := PiTensorProduct.lift.surjective ψ
    have h := LinearMap.congr_fun (lift_coboundary k A (TauCeti.hochschildCoboundary k A k n g)) x
    rw [TauCeti.hochschildCoboundary_hochschildCoboundary, map_zero, lift_coboundary] at h
    exact h.symm

/-- In degree zero every functional on the commutative algebra is a trace. -/
theorem hkrOnCohomology_surjective_zero :
    Function.Surjective (hkrOnCohomology k A 0 (hkrCochain_mem_cocycles k A 0)) := by
  apply surjective_iff_representatives.mpr
  intro g _
  let e := exteriorPower.zeroEquiv A (KaehlerDifferential k A)
  let f := (MultilinearMap.ofSubsingleton (RingHom.id k) A k (0 : Fin 1)).symm g
  let ψ := f ∘ₗ (e.restrictScalars k).toLinearMap
  have h : hkrCochain k A 0 ψ = g := by
    ext a
    rw [hkrCochain_apply]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, ψ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, e, map_smul,
      exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    change g (fun _ ↦ a 0) = g a
    exact congrArg g (funext fun i ↦ congrArg a (Subsingleton.elim (α := Fin 1) 0 i))
  exact ⟨ψ, h ▸ by simp⟩

private noncomputable def pairFunctional (g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k) :
    A ⊗[k] A →ₗ[k] k :=
  TensorProduct.lift (((MultilinearMap.ofSubsingletonₗ k (RingHom.id k) A k (0 : Fin 1)).symm :
    _ ≃ₗ[k] _).toLinearMap.comp g.curryLeft)

private theorem pairFunctional_tmul (g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k)
    (a b : A) : pairFunctional k A g (a ⊗ₜ[k] b) = g ![a, b] := by
  change g (Fin.cons a (fun _ ↦ b)) = g ![a, b]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem pairFunctional_boundary {g : MultilinearMap (RingHom.id k) (fun _ : Fin 2 ↦ A) k}
    (hg : g ∈ TauCeti.hochschildCocycles k A k 1) : (pairFunctional k A g).comp
      ((KaehlerDifferential.Hochschild.boundaryTwo k A).restrictScalars k) = 0 := by
  refine TensorProduct.ext (LinearMap.ext fun a ↦ TensorProduct.ext' fun b c ↦ ?_)
  change pairFunctional k A g (KaehlerDifferential.Hochschild.boundaryTwo k A
    (a ⊗ₜ[k] (b ⊗ₜ[k] c))) = 0
  rw [KaehlerDifferential.Hochschild.boundaryTwo_tmul, map_add, map_sub]
  simp only [pairFunctional_tmul]
  exact (TauCeti.hochschildCoboundary_one_apply k A k g ![a, b, c]).symm.trans
    (DFunLike.congr_fun (TauCeti.mem_hochschildCocycles_iff.mp hg) _)

/-- In degree one the presentation of Kähler differentials gives all Hochschild cocycles. -/
theorem hkrOnCohomology_surjective_one :
    Function.Surjective (hkrOnCohomology k A 1 (hkrCochain_mem_cocycles k A 1)) := by
  apply surjective_iff_representatives.mpr
  intro g hg
  let η := (KaehlerDifferential.D k A).tensorProductTo.restrictScalars k
  have hf : pairFunctional k A g ∈ LinearMap.range η.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.Hochschild.boundaryTwo_exact k A z).mp hz
    exact LinearMap.congr_fun (pairFunctional_boundary k A hg) y
  obtain ⟨f, he⟩ := hf
  let e := exteriorPower.oneEquiv A (KaehlerDifferential k A)
  let ψ := f.comp (e.restrictScalars k).toLinearMap
  have h : hkrCochain k A 1 ψ = g := by
    ext a
    rw [hkrCochain_apply]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ψ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, e, map_smul,
      exteriorPower.oneEquiv_ιMulti]
    have hv := LinearMap.congr_fun he (a 0 ⊗ₜ[k] a 1)
    rw [pairFunctional_tmul] at hv
    change f (a 0 • KaehlerDifferential.D k A (a 1)) = _ at hv
    refine hv.trans (congrArg g ?_)
    funext i
    fin_cases i <;> rfl
  exact ⟨ψ, h ▸ by simp⟩

end MathlibExt.RingTheory.DualHochschildForms
