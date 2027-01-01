/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.TensorProduct.Free
import MathlibExt.RingTheory.Flat.KernelOfFlatSurjection

/-!
# Finite projective resolutions of complexes of modules

Bounded complexes of modules whose last term is zero, with flat forms over finitely generated
subrings that the differentials respect, have resolutions by finite projective modules under a
condition on families of elements.

## Main declarations

* `ProductCriterion.ModSeq.Perf`: the complexes that receive a quasi-isomorphism from a bounded
  complex of finite projective modules.
* `SubringLattice.Lattice`: the flat forms of a module over finitely generated subrings.
* `SubringLattice.exists_resolution_of_lattices`: finite projective resolutions of such complexes,
  under this condition.
-/

@[expose] public section

/-! ## Complexes of modules and attaching a finite free module

Let `M` be a complex of modules over a commutative ring `k`, indexed downwards by `ℕ`, and let `φ`
be a map from a finite free module that generates the last module modulo boundaries. Attaching `φ`
makes the complex shorter. A quasi-isomorphism from `P` to the shorter complex gives one to `M` from
`P` with the free module added at the end (`ModSeq.QIso.extend`). -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

universe v

/- A complex `⋯ → X 2 → X 1 → X 0`. -/
structure ModSeq (k : Type v) [CommRing k] where
  /- The modules. -/
  X : ℕ → ModuleCat.{v} k
  /- The differentials. -/
  d : ∀ i, X (i + 1) →ₗ[k] X i
  d_d : ∀ i x, d i (d (i + 1) x) = 0

variable {k : Type v} [CommRing k]

/- The product of two flat modules is flat. -/
private theorem flat_prod {k : Type*} [CommRing k] (A B : Type*) [AddCommGroup A] [Module k A]
    [AddCommGroup B]
    [Module k B]
    [Module.Flat k A] [Module.Flat k B] : Module.Flat k (A × B) := by
  refine Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr fun N N' _ _ _ _ g hg => ?_
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h₁ : (LinearMap.fst k A B).lTensor N x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := A) g hg (by
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx, map_zero])
  have h₂ : (LinearMap.snd k A B).lTensor N x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) g hg (by
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx, map_zero])
  have h : x = (LinearMap.inl k A B).lTensor N ((LinearMap.fst k A B).lTensor N x) +
      (LinearMap.inr k A B).lTensor N ((LinearMap.snd k A B).lTensor N x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, ← LinearMap.add_apply, ← LinearMap.lTensor_add]
    have : LinearMap.inl k A B ∘ₗ LinearMap.fst k A B + LinearMap.inr k A B ∘ₗ LinearMap.snd k A B =
        LinearMap.id := by ext <;> simp
    rw [this, LinearMap.lTensor_id, LinearMap.id_apply]
  rw [h, h₁, h₂, map_zero, map_zero, add_zero]

namespace ModSeq

variable (M : ModSeq k)

/- The cycles in degree `i`. -/
def Cyc : ∀ i, M.X i → Prop
  | 0, _ => True
  | i + 1, x => M.d i x = 0

/- A map of complexes that is bijective on homology. -/
structure QIso (P M : ModSeq k) where
  /- The maps. -/
  f : ∀ i, P.X i →ₗ[k] M.X i
  comm : ∀ i x, M.d i (f (i + 1) x) = f i (P.d i x)
  surj : ∀ i y, M.Cyc i y → ∃ p, P.Cyc i p ∧ ∃ w, f i p = y + M.d i w
  inj : ∀ i p, P.Cyc i p → (∃ w, f i p = M.d i w) → ∃ q, P.d i q = p

variable {M}

section Attach

variable (M) {m : ℕ} (φ : (Fin m → k) →ₗ[k] M.X 0)

/- Pairs `(y, v)` with `d y = φ v`. -/
def pairs : Submodule k (M.X 1 × (Fin m → k)) := LinearMap.ker ((M.d 0).coprod (-φ))

/- The condition for a pair to lie in `pairs`. -/
theorem mem_pairs {p : M.X 1 × (Fin m → k)} : p ∈ pairs M φ ↔ M.d 0 p.1 = φ p.2 := by
  simp [pairs, add_neg_eq_zero]

/- The complex after attaching the free module `φ` in degree `0`. -/
def attach : ModSeq k where
  X
    | 0 => ModuleCat.of k (pairs M φ)
    | i + 1 => M.X (i + 2)
  d
    | 0 => ((LinearMap.inl k _ _).comp (M.d 1)).codRestrict (pairs M φ) fun x => by
        simp [mem_pairs, M.d_d]
    | i + 1 => M.d (i + 2)
  d_d
    | 0, x => Subtype.ext (by
        change (M.d 1 (M.d 2 x), (0 : Fin m → k)) = 0
        rw [M.d_d]; rfl)
    | i + 1, x => M.d_d (i + 2) x

/- The inclusion of the new last module. -/
def attachVal : (attach M φ).X 0 →ₗ[k] M.X 1 × (Fin m → k) := (pairs M φ).subtype

variable {M φ}
variable (hφ : ∀ x, ∃ v y, x = φ v + M.d 0 y)

include hφ in
/- If `φ` generates the last module modulo boundaries, then `d - φ` is surjective. -/
private theorem coprod_surjective : Function.Surjective ((M.d 0).coprod (-φ)) := fun x => by
  obtain ⟨v, y, rfl⟩ := hφ x
  exact ⟨(y, -v), by simp [add_comm]⟩

end Attach

/- The complex with one more free module at the end. -/
def extend (P : ModSeq k) {m : ℕ} (δ : P.X 0 →ₗ[k] (Fin m → k)) (hδ : ∀ x, δ (P.d 0 x) = 0) :
    ModSeq k where
  X
    | 0 => ModuleCat.of k (Fin m → k)
    | i + 1 => P.X i
  d
    | 0 => δ
    | i + 1 => P.d i
  d_d
    | 0, x => hδ x
    | i + 1, x => P.d_d i x

/- If `φ` generates the last module modulo boundaries, a quasi-isomorphism to the complex with `φ`
attached gives one to the original complex. -/
def QIso.extend {m : ℕ} {φ : (Fin m → k) →ₗ[k] M.X 0} (hφ : ∀ x, ∃ v y, x = φ v + M.d 0 y)
    {P : ModSeq k} (q : QIso P (attach M φ)) :
    QIso (P.extend ((LinearMap.snd k _ _ ∘ₗ attachVal M φ) ∘ₗ q.f 0) fun x => by
      rw [LinearMap.comp_apply, ← q.comm]; rfl) M where
  f
    | 0 => φ
    | 1 => (LinearMap.fst k _ _ ∘ₗ attachVal M φ) ∘ₗ q.f 0
    | i + 2 => q.f (i + 1)
  comm
    | 0, x => (mem_pairs M φ).mp (q.f 0 x).2
    | 1, x => congrArg (fun y => (attachVal M φ y).1) (q.comm 0 x)
    | i + 2, x => q.comm (i + 1) x
  surj
    | 0, y, _ => by
      obtain ⟨v, w, h⟩ := hφ y
      exact ⟨v, trivial, -w, by rw [h, map_neg]; exact (add_neg_cancel_right _ _).symm⟩
    | 1, y, hy => by
      have hy : M.d 0 y = 0 := hy
      obtain ⟨p, -, w, h⟩ := q.surj 0 (⟨(y, 0), (mem_pairs M φ).mpr (by rw [hy, map_zero])⟩ :
        pairs M φ) trivial
      have h' : attachVal M φ (q.f 0 p) = (y, 0) + (M.d 1 w, 0) := congrArg (attachVal M φ) h
      refine ⟨p, ?_, w, ?_⟩
      · change (attachVal M φ (q.f 0 p)).2 = 0
        rw [h']; simp
      · change (attachVal M φ (q.f 0 p)).1 = _
        rw [h']; rfl
    | i + 2, y, hy => by
      refine q.surj (i + 1) y ?_
      cases i with
      | zero => exact Subtype.ext (Prod.ext hy rfl)
      | succ i => exact hy
  inj
    | 0, p, _, ⟨w, hw⟩ => by
      obtain ⟨p', -, w', h⟩ := q.surj 0 (⟨(w, p), (mem_pairs M φ).mpr hw.symm⟩ : pairs M φ) trivial
      have h' : attachVal M φ (q.f 0 p') = (w, p) + (M.d 1 w', 0) := congrArg (attachVal M φ) h
      refine ⟨p', ?_⟩
      change (attachVal M φ (q.f 0 p')).2 = p
      rw [h']; exact add_zero p
    | 1, p, hp, ⟨w, hw⟩ => q.inj 0 p trivial ⟨w, Subtype.ext (Prod.ext hw hp)⟩
    | i + 2, p, hp, hw => q.inj (i + 1) p hp hw

end ModSeq

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

end

@[expose] public section

/-! ## Attaching free modules to perfect complexes

If a complex of modules receives a quasi-isomorphism from a complex of finite projective modules in
the degrees `0, …, l + 1`, then, after attaching finitely many generators of its last homology
module, it receives one from such a complex in the degrees `0, …, l`. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion.ModSeq

universe v

variable {k : Type v} [CommRing k]

/- The complex receives a quasi-isomorphism from a complex of finite projective modules in the
degrees `0, …, l`. -/
def Perf (l : ℕ) (X : ModSeq k) : Prop := ∃ K : ModSeq k,
  (∀ i, Module.Finite k (K.X i) ∧ Module.Projective k (K.X i)) ∧
    (∀ i, l < i → Subsingleton (K.X i)) ∧ Nonempty (QIso K X)

variable {X : ModSeq k}

/- The last homology module of a perfect complex is finitely generated. -/
theorem Perf.exists_generators {l : ℕ} (h : X.Perf l) : ∃ t : Finset (X.X 0),
    ∀ x, ∃ y ∈ Submodule.span k (t : Set (X.X 0)), ∃ w, x = y + X.d 0 w := by
  classical
  obtain ⟨K, hK, -, ⟨q⟩⟩ := h
  have := (hK 0).1
  obtain ⟨t, ht⟩ := (Module.finite_def (R := k) (M := K.X 0)).mp (hK 0).1
  refine ⟨t.image (q.f 0), fun x => ?_⟩
  obtain ⟨p, -, w, hw⟩ := q.surj 0 x trivial
  refine ⟨q.f 0 p, ?_, -w, by rw [hw, map_neg]; exact (add_neg_cancel_right _ _).symm⟩
  rw [Finset.coe_image, ← Submodule.map_span, ht]
  exact ⟨p, trivial, rfl⟩

variable {m : ℕ} {φ : (Fin m → k) →ₗ[k] X.X 0}

/- **Attaching generators shortens a perfect complex.** If the complex is perfect in the degrees
`0, …, l + 1` and a map `φ` from a finite free module is onto its last homology module, the complex
with `φ` attached is perfect in the degrees `0, …, l`. -/
theorem Perf.attach {l : ℕ} (h : X.Perf (l + 1)) (hφ : ∀ x, ∃ v y, x = φ v + X.d 0 y) :
    (ModSeq.attach X φ).Perf l := by
  obtain ⟨K, hK, hK0, ⟨q⟩⟩ := h
  -- lift the generators to `K`
  have hlift : ∀ j : Fin m, ∃ (p : K.X 0) (w : X.X 1),
      q.f 0 p = φ (Pi.single j 1) + X.d 0 w := fun j => by
    obtain ⟨p, -, w, hw⟩ := q.surj 0 (φ (Pi.single j 1)) trivial
    exact ⟨p, w, hw⟩
  choose κ ω hκ using hlift
  let ψ : (Fin m → k) →ₗ[k] K.X 0 := Fintype.linearCombination k κ
  let Ω : (Fin m → k) →ₗ[k] X.X 1 := Fintype.linearCombination k ω
  have hψ : ∀ v, q.f 0 (ψ v) = φ v + X.d 0 (Ω v) := by
    have : q.f 0 ∘ₗ ψ = φ + X.d 0 ∘ₗ Ω := LinearMap.pi_ext' fun j => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_single, ψ, Ω,
        Fintype.linearCombination_apply_single, one_smul]
      exact hκ j)
    exact fun v => LinearMap.congr_fun this v
  have hgen : ∀ b : K.X 0, ∃ v y, b = ψ v + K.d 0 y := fun b => by
    obtain ⟨v, y, e⟩ := hφ (q.f 0 b)
    obtain ⟨a, ha⟩ := q.inj 0 (b - ψ v) trivial ⟨y - Ω v, by
      rw [map_sub, hψ, e, map_sub]; abel⟩
    exact ⟨v, a, by rw [ha]; abel⟩
  have hf : ∀ i x, X.d i (q.f (i + 1) x) = q.f i (K.d i x) := q.comm
  obtain ⟨F, hF⟩ : ∃ F : K.pairs ψ →ₗ[k] X.pairs φ,
      ∀ p, (F p).1 = (q.f 1 p.1.1 - Ω p.1.2, p.1.2) :=
    ⟨(((q.f 1 ∘ₗ LinearMap.fst k _ _ - Ω ∘ₗ LinearMap.snd k _ _).prod (LinearMap.snd k _ _)) ∘ₗ
      (K.pairs ψ).subtype).codRestrict (X.pairs φ) fun p => by
        rw [mem_pairs]
        change X.d 0 (q.f 1 p.1.1 - Ω p.1.2) = φ p.1.2
        rw [map_sub, hf, (mem_pairs K ψ).mp p.2, hψ, add_sub_cancel_right], fun p => rfl⟩
  refine ⟨ModSeq.attach K ψ, ?_, ?_, ⟨?_⟩⟩
  · rintro (_ | i)
    · have := (hK 0).1; have := (hK 0).2; have := (hK 1).1; have := (hK 1).2
      -- the kernel of a surjection between finite projective modules
      let g : (K.X 1 × (Fin m → k)) →ₗ[k] K.X 0 := (K.d 0).coprod (-ψ)
      obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g LinearMap.id (coprod_surjective hgen)
      let r : (K.X 1 × (Fin m → k)) →ₗ[k] LinearMap.ker g :=
        (LinearMap.id - σ ∘ₗ g).codRestrict _ fun x => by
          have := LinearMap.congr_fun hσ (g x)
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          simp [this]
      have hr : r ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := LinearMap.ext fun x =>
        Subtype.ext (by simp [r, LinearMap.mem_ker.mp x.2])
      have h1 : Module.Finite k (LinearMap.ker g) :=
        Module.Finite.of_surjective r fun x => ⟨x.1, LinearMap.congr_fun hr x⟩
      have h2 : Module.Projective k (LinearMap.ker g) := Module.Projective.of_split _ r hr
      exact ⟨h1, h2⟩
    · exact hK (i + 2)
  · intro i hi
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact hK0 (i + 2) (by omega)
  · have comm₀ : ∀ x : K.X 2, ((X.d 1 (q.f 2 x), 0) : X.X 1 × (Fin m → k)) =
        (q.f 1 (K.d 1 x) - Ω 0, 0) := fun x => by rw [hf 1 x, map_zero, sub_zero]
    have surj₀ : ∀ p : X.pairs φ, ∃ (r : K.pairs ψ) (w : X.X 2),
        (F r).1 = p.1 + (X.d 1 w, (0 : Fin m → k)) := fun p => by
      have hp : X.d 0 p.1.1 = φ p.1.2 := (mem_pairs X φ).mp p.2
      -- the generators involved are a boundary in `K`
      obtain ⟨a, ha⟩ := q.inj 0 (ψ p.1.2) trivial ⟨p.1.1 + Ω p.1.2, by rw [hψ, map_add, hp]⟩
      obtain ⟨b, hb, w, hw⟩ := q.surj 1 (p.1.1 + Ω p.1.2 - q.f 1 a) (by
        change X.d 0 _ = 0
        rw [map_sub, map_add, hp, hf, ha, hψ, sub_self])
      have hb : K.d 0 b = 0 := hb
      refine ⟨⟨(a + b, p.1.2), (mem_pairs K ψ).mpr (by rw [map_add, ha, hb, add_zero])⟩, w, ?_⟩
      rw [hF]
      refine Prod.ext ?_ (add_zero _).symm
      change q.f 1 (a + b) - Ω p.1.2 = p.1.1 + X.d 1 w
      rw [map_add, hw]; abel
    have inj₀ : ∀ p : K.pairs ψ, (∃ w : X.X 2, (F p).1 = (X.d 1 w, (0 : Fin m → k))) →
        ∃ b : K.X 2, ((K.d 1 b, 0) : K.X 1 × (Fin m → k)) = p.1 := fun p ⟨w, hw⟩ => by
      rw [hF] at hw
      have h2 : p.1.2 = 0 := congrArg Prod.snd hw
      have h1 : q.f 1 p.1.1 = X.d 1 w := by
        have := congrArg Prod.fst hw
        rw [h2, map_zero, sub_zero] at this
        exact this
      obtain ⟨b, hb⟩ := q.inj 1 p.1.1 (by
        change K.d 0 _ = 0
        rw [(mem_pairs K ψ).mp p.2, h2, map_zero]) ⟨w, h1⟩
      exact ⟨b, Prod.ext hb h2.symm⟩
    exact
      { f := fun
          | 0 => F
          | i + 1 => q.f (i + 2)
        comm := fun
          | 0, x => Subtype.ext ((comm₀ x).trans (hF ((ModSeq.attach K ψ).d 0 x)).symm)
          | i + 1, x => hf (i + 2) x
        surj := fun
          | 0, p, _ => by
            obtain ⟨r, w, h⟩ := surj₀ p
            exact ⟨r, trivial, w, Subtype.ext h⟩
          | 1, y, hy => q.surj 2 y (congrArg (fun z : X.pairs φ => z.1.1) hy) |>.imp fun p hp =>
            ⟨Subtype.ext (Prod.ext hp.1 rfl), hp.2⟩
          | i + 2, y, hy => q.surj (i + 3) y hy
        inj := fun
          | 0, p, _, ⟨w, hw⟩ => by
            obtain ⟨b, hb⟩ := inj₀ p ⟨w, congrArg Subtype.val hw⟩
            exact ⟨b, Subtype.ext hb⟩
          | 1, p, hp, hw => q.inj 2 p (congrArg (fun z : K.pairs ψ => z.1.1) hp) hw
          | i + 2, p, hp, hw => q.inj (i + 3) p hp hw }

/- A complex that is perfect in degree `0` only has finite projective last homology and no other
homology. -/
theorem Perf.zero (h : X.Perf 0) :
    (Module.Finite k (X.X 0 ⧸ LinearMap.range (X.d 0)) ∧
      Module.Projective k (X.X 0 ⧸ LinearMap.range (X.d 0))) ∧
      ∀ i y, X.d i y = 0 → ∃ w, y = X.d (i + 1) w := by
  obtain ⟨K, hK, hK0, ⟨q⟩⟩ := h
  have := (hK 0).1; have := (hK 0).2
  have h1 : ∀ i (y : K.X (i + 1)), y = 0 := fun i y => by
    have := hK0 (i + 1) (Nat.succ_pos i); exact Subsingleton.elim _ _
  let e : K.X 0 →ₗ[k] X.X 0 ⧸ LinearMap.range (X.d 0) := (LinearMap.range (X.d 0)).mkQ ∘ₗ q.f 0
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).mpr fun p hp => ?_, fun y => ?_⟩
    · obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hp
      obtain ⟨a, rfl⟩ := q.inj 0 p trivial ⟨w, hw.symm⟩
      rw [h1 0 a, map_zero]
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨p, -, w, hw⟩ := q.surj 0 y trivial
      refine ⟨p, ?_⟩
      change Submodule.Quotient.mk (q.f 0 p) = _
      rw [hw, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self (X.d 0) w), add_zero]
  let e' := LinearEquiv.ofBijective e he
  refine ⟨⟨Module.Finite.equiv e', Module.Projective.of_equiv e'⟩, fun i y hy => ?_⟩
  obtain ⟨p, -, w, hw⟩ := q.surj (i + 1) y hy
  rw [h1 i p, map_zero] at hw
  exact ⟨-w, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hw.symm⟩

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion.ModSeq

end

@[expose] public section

/-! ## Flat forms of modules over subrings

A *form* of an `A`-module `X` over a subring `s` of `A` is a flat `s`-submodule whose base change to
`A` is `X`. Forms can be extended to larger subrings, and the kernel of a surjection that maps a
form onto a form has an induced form. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

universe v w

variable {A : Type v} [CommRing A] {X : Type w} [AddCommGroup X] [Module A X]

/- A flat submodule over a subring whose base change is the whole module. -/
structure IsForm (s : Subring A) (L : Submodule s X) : Prop where
  flat : Module.Flat s L
  base : IsBaseChange A (L.subtype : L →ₗ[s] X)

variable {s s' : Subring A}

/- The extension of a submodule to a larger subring. -/
def ext (s' : Subring A) (L : Submodule s X) : Submodule s' X := Submodule.span s' (L : Set X)

/- A submodule lies in its extension. -/
theorem le_ext (L : Submodule s X) : (L : Set X) ⊆ ext s' L := Submodule.subset_span

/- Extensions to larger subrings compose. -/
private theorem ext_ext {s'' : Subring A} (h : s' ≤ s'') (L : Submodule s X) :
    ext s'' (ext s' L) = ext s'' L := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx => ?_)
    (Submodule.span_mono (le_ext L))
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a.1, h a.2⟩ : s'') hx

/- The extension to the same subring is the submodule itself. -/
private theorem ext_self (L : Submodule s X) : ext s L = L := Submodule.span_eq L

/- **Extension of scalars.** If `L` is a flat form over `s`, the submodule that it spans over a
larger subring `s'` is a flat form over `s'`. -/
theorem IsForm.ext (h : s ≤ s') {L : Submodule s X} (hL : IsForm s L) : IsForm s' (ext s' L) := by
  let _ : Algebra s s' := (Subring.inclusion h).toAlgebra
  have : IsScalarTower s s' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower s s' X := ⟨fun a b x => mul_smul (a : A) (b : A) x⟩
  have := hL.flat
  let ι : L →ₗ[s] SubringLattice.ext s' L :=
    { toFun := fun x => ⟨x, le_ext L x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : IsBaseChange s' ι := by
    let g : s' ⊗[s] L →ₗ[s'] SubringLattice.ext s' L := ι.liftBaseChange s'
    have hg : ∀ c x, g (c ⊗ₜ[s] x) = c • ι x := fun c x => LinearMap.liftBaseChange_tmul _ _ _ _
    -- compare with the base change to `A`
    let j : s' →ₗ[s] A := { toFun := Subtype.val, map_add' := fun _ _ => rfl,
                            map_smul' := fun _ _ => rfl }
    have hj : Function.Injective (j.rTensor L) :=
      Module.Flat.rTensor_preserves_injective_linearMap j Subtype.val_injective
    have hgj : ∀ z, ((g z : SubringLattice.ext s' L) : X) = hL.base.equiv (j.rTensor L z) := by
      intro z
      induction z with
      | add z z' h h' => simp only [map_add, Submodule.coe_add, h, h']
      | tmul c x =>
        rw [hg, LinearMap.rTensor_tmul, IsBaseChange.equiv_tmul]
        rfl
    refine IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨fun z z' h => ?_, fun y => ?_⟩)
      fun x => (hg 1 x).trans (one_smul _ _)
    · exact hj (hL.base.equiv.injective ((hgj z).symm.trans ((congrArg _ h).trans (hgj z'))))
    · obtain ⟨y, hy⟩ := y
      induction hy using Submodule.span_induction with
      | mem x hx => exact ⟨1 ⊗ₜ[s] ⟨x, hx⟩, (hg _ _).trans (one_smul _ _)⟩
      | zero => exact ⟨0, map_zero g⟩
      | add x y hx hy h h' =>
        obtain ⟨a, ha⟩ := h
        obtain ⟨b, hb⟩ := h'
        exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
      | smul c x hx h =>
        obtain ⟨a, ha⟩ := h
        exact ⟨c • a, by rw [map_smul, ha]; rfl⟩
  exact ⟨Module.Flat.isBaseChange s s' L _ hι, IsBaseChange.of_comp hι (by
    have : ((SubringLattice.ext s' L).subtype.restrictScalars s) ∘ₗ ι = L.subtype := rfl
    rw [this]; exact hL.base)⟩

/- **Kernels.** The kernel of a surjection that maps a form onto a form has the induced form. -/
private theorem IsForm.ker {Y : Type w} [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y)
    {K : Submodule s X}
    {H : Submodule s Y} (hK : IsForm s K) (hH : IsForm s H) (hf : ∀ x ∈ K, f x ∈ H)
    (hf' : ∀ y ∈ H, ∃ x ∈ K, f x = y) :
    IsForm s (K.comap ((LinearMap.ker f).subtype.restrictScalars s)) := by
  have := hK.flat
  have := hH.flat
  let N : Submodule s (LinearMap.ker f) := K.comap ((LinearMap.ker f).subtype.restrictScalars s)
  let f₀ : K →ₗ[s] H :=
    { toFun := fun x => ⟨f x, hf x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f _ _)
      map_smul' := fun c x => Subtype.ext (map_smul f (c : A) (x : X)) }
  have hf₀ : Function.Surjective f₀ := fun y => by
    obtain ⟨x, hx, e⟩ := hf' y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let i : N →ₗ[s] K :=
    { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hi : Function.Injective i := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : X)) h))
  have hex : Function.Exact i f₀ := fun x => by
    constructor
    · intro h
      exact ⟨⟨⟨x, LinearMap.mem_ker.mpr (congrArg Subtype.val h)⟩, x.2⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (LinearMap.mem_ker.mp y.1.2)
  have hinj : Function.Injective (i.lTensor A) :=
    LinearMap.lTensor_injective_of_exact_of_flat _ hf₀ _ hi hex _
  have hflat : Module.Flat s N := by
    have : Module.Flat s (LinearMap.ker f₀) := Module.Flat.kernel_of_surjective _ hf₀
    refine Module.Flat.of_linearEquiv (LinearEquiv.ofBijective
      (i.codRestrict (LinearMap.ker f₀) fun x => (hex _).mpr ⟨x, rfl⟩)
          ⟨fun x y h => ?_, fun x => ?_⟩)
    · exact hi (congrArg Subtype.val h)
    · obtain ⟨y, hy⟩ := (hex x.1).mp x.2
      exact ⟨y, Subtype.ext hy⟩
  let g : A ⊗[s] N →ₗ[A] LinearMap.ker f := (N.subtype : N →ₗ[s] LinearMap.ker f).liftBaseChange A
  have hg : ∀ c x, g (c ⊗ₜ[s] x) = c • (x : LinearMap.ker f) := fun c x =>
    LinearMap.liftBaseChange_tmul _ _ _ _
  have hgK : ∀ z, ((g z : LinearMap.ker f) : X) = hK.base.equiv (i.lTensor A z) := fun z => by
    induction z with
    | add z z' h h' => simp only [map_add, Submodule.coe_add, h, h']
    | tmul c x => rw [hg, LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul]; rfl
  have hfK : ∀ z, f (hK.base.equiv z) = hH.base.equiv (f₀.lTensor A z) := fun z => by
    induction z with
    | add z z' h h' => simp only [map_add, h, h']
    | tmul c x =>
      rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, map_smul]
      rfl
  refine ⟨hflat, IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨fun z z' h => ?_, fun y => ?_⟩)
    fun x => (hg 1 x).trans (one_smul _ _)⟩
  · exact hinj (hK.base.equiv.injective ((hgK z).symm.trans ((congrArg _ h).trans (hgK z'))))
  · obtain ⟨t, ht⟩ := hK.base.equiv.surjective (y : X)
    have h0 : f₀.lTensor A t = 0 := hH.base.equiv.injective (by
      rw [← hfK, ht, map_zero]; exact LinearMap.mem_ker.mp y.2)
    obtain ⟨z, hz⟩ := (lTensor_exact A hex hf₀ t).mp h0
    exact ⟨z, Subtype.ext (by rw [hgK, hz, ht])⟩

/- The product of two forms. -/
private theorem IsForm.prod {Y : Type w} [AddCommGroup Y] [Module A Y] {K : Submodule s X}
    {H : Submodule s Y} (hK : IsForm s K) (hH : IsForm s H) : IsForm s (K.prod H) := by
  have := hK.flat
  have := hH.flat
  let e : K.prod H ≃ₗ[s] K × H :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1, z.2), z.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hflat : Module.Flat s (K × H) := ProductCriterion.flat_prod K H
  exact ⟨Module.Flat.of_linearEquiv e,
    IsBaseChange.comp_equiv e (K.subtype.prodMap H.subtype)
      (IsBaseChange.prodMap K.subtype H.subtype hK.base hH.base)⟩

/- The functions with values in the subring. -/
def pow (s : Subring A) (m : ℕ) : Submodule s (Fin m → A) where
  carrier := {v | ∀ j, v j ∈ s}
  add_mem' := fun h h' j => add_mem (h j) (h' j)
  zero_mem' := fun _ => zero_mem s
  smul_mem' := fun c _ h j => mul_mem c.2 (h j)

/- The functions with values in the subring are a form of the free module. -/
private theorem isForm_pow (s : Subring A) (m : ℕ) : IsForm s (pow s m) := by
  let e : pow s m ≃ₗ[s] (Fin m → s) :=
    { toFun := fun v j => ⟨v.1 j, v.2 j⟩
      invFun := fun v => ⟨fun j => v j, fun j => (v j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : (Fin m → s) →ₗ[s] (Fin m → A) :=
    LinearMap.pi fun i => Algebra.linearMap s A ∘ₗ LinearMap.proj i
  have hf : IsBaseChange A f := IsBaseChange.pi (fun _ : Fin m => Algebra.linearMap s A)
    fun _ => IsBaseChange.linearMap s A
  have h : (pow s m).subtype = f ∘ₗ e.toLinearMap := LinearMap.ext fun v => funext fun j => rfl
  exact ⟨Module.Flat.of_linearEquiv e, h ▸ IsBaseChange.comp_equiv e f hf⟩

/- A subring that is generated by a finite set. -/
def Fg (s : Subring A) : Prop := ∃ F : Finset A, s = Subring.closure (F : Set A)

/- Finitely generated subrings are Noetherian. -/
private theorem Fg.noetherian (h : Fg s) : IsNoetherianRing s := by
  obtain ⟨F, rfl⟩ := h
  exact is_noetherian_subring_closure _ F.finite_toSet

/- The subring generated by two finitely generated subrings is finitely generated. -/
theorem Fg.sup (h : Fg s) (h' : Fg s') : Fg (s ⊔ s') := by
  classical
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', rfl⟩ := h'
  exact ⟨F ∪ F', by rw [Finset.coe_union, Subring.closure_union]⟩

private theorem Fg.exists_mem (h : Fg s) (a : A) : ∃ s', Fg s' ∧ s ≤ s' ∧ a ∈ s' := by
  classical
  obtain ⟨F, rfl⟩ := h
  exact ⟨Subring.closure ((insert a F : Finset A) : Set A), ⟨_, rfl⟩,
    Subring.closure_mono (by simp), Subring.subset_closure (by simp)⟩

/- Extensions grow with the subring. -/
theorem mem_ext_of_le {s'' : Subring A} (h : s' ≤ s'') {L : Submodule s X} {x : X}
    (hx : x ∈ ext s' L) : x ∈ ext s'' L := by
  rw [← ext_ext h]; exact le_ext _ hx

/- If a form is over a finitely generated subring, every element of the module lies in its extension
to some larger finitely generated subring. -/
private theorem IsForm.exists_mem_ext (hs : Fg s) {L : Submodule s X} (hL : IsForm s L) (x : X) :
    ∃ s', Fg s' ∧ s ≤ s' ∧ x ∈ SubringLattice.ext s' L := by
  obtain ⟨z, rfl⟩ := hL.base.equiv.surjective x
  induction z with
  | add z z' h h' =>
    obtain ⟨a, ha, hsa, hz⟩ := h
    obtain ⟨b, hb, hsb, hz'⟩ := h'
    exact ⟨a ⊔ b, ha.sup hb, hsa.trans le_sup_left, by
      rw [map_add]
      exact add_mem (mem_ext_of_le le_sup_left hz) (mem_ext_of_le le_sup_right hz')⟩
  | tmul c x =>
    obtain ⟨s', h, hs', hc⟩ := hs.exists_mem c
    exact ⟨s', h, hs', by
      rw [IsBaseChange.equiv_tmul]
      exact Submodule.smul_mem _ (⟨c, hc⟩ : s') (le_ext L x.2)⟩

/- If a form is over a finitely generated subring, any finitely many elements of the module lie in
its extension to one larger finitely generated subring. -/
theorem IsForm.exists_subset_ext (hs : Fg s) {L : Submodule s X} (hL : IsForm s L)
    (t : Finset X) : ∃ s', Fg s' ∧ s ≤ s' ∧ (t : Set X) ⊆ SubringLattice.ext s' L := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨s, hs, le_rfl, by simp⟩
  | insert x t _ ih =>
    obtain ⟨a, ha, hsa, hx⟩ := hL.exists_mem_ext hs x
    obtain ⟨b, hb, hsb, ht⟩ := ih
    refine ⟨a ⊔ b, ha.sup hb, hsa.trans le_sup_left, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨mem_ext_of_le le_sup_left hx, fun y hy => mem_ext_of_le le_sup_right (ht hy)⟩

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

end

@[expose] public section

/-! ## Finite projective resolutions from forms over finitely generated subrings

Let `M` be a bounded complex of modules over a commutative ring `A` with flat forms over a finitely
generated subring that the differentials respect. Suppose that, for every finitely generated subring
`s` that contains it, and separately in each index, the following elements lie, up to boundaries of
elements of the form over a larger finitely generated subring, in one finitely generated module over
that subring: the elements of the form over `s` of the last module, and in every other index the
elements of the form over `s` whose boundary lies in a given finitely generated `s`-module. Then `M`
receives a quasi-isomorphism from a bounded complex of finite projective modules. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

open ProductCriterion BoundedFamily

universe v

variable {A : Type v} [CommRing A]

/- Flat forms of the modules of a complex over a finitely generated subring. -/
structure Forms (M : ModSeq A) where
  /- The subring. -/
  s₀ : Subring A
  fg : Fg s₀
  /- The flat forms. -/
  L : ∀ i, Submodule s₀ (M.X i)
  form : ∀ i, IsForm s₀ (L i)
  d_mem : ∀ i, ∀ x ∈ L (i + 1), M.d i x ∈ L i

variable {M : ModSeq A} (H : Forms M)

/- The form over a larger subring. -/
def Forms.lat (s : Subring A) (i : ℕ) : Submodule s (M.X i) := ext s (H.L i)

private theorem Forms.lat_mono {s s' : Subring A} (h : s ≤ s') {i : ℕ} {x : M.X i}
    (hx : x ∈ H.lat s i) :
    x ∈ H.lat s' i := mem_ext_of_le h hx

/- The extensions to subrings that contain `s₀` are forms. -/
private theorem Forms.isForm {s : Subring A} (h : H.s₀ ≤ s) (i : ℕ) : IsForm s (H.lat s i) :=
  (H.form i).ext h

/- The finiteness condition. For every finitely generated subring `s` that contains `s₀`, and
separately in each index, the following elements lie in one finitely generated module over a larger
finitely generated subring `s'`, up to boundaries of elements of the form over `s'`: the elements of
the form over `s` of the last module, and, in every other index, the elements of the form over `s`
whose boundary lies in a given finitely generated `s`-module. The subring `s'` and the module over
it may depend on the index and on the given `s`-module. -/
structure Forms.Star : Prop where
  top : ∀ s, Fg s → H.s₀ ≤ s → ∃ s', Fg s' ∧ s ≤ s' ∧ ∃ t : Finset (M.X 0),
    ∀ u ∈ H.lat s 0, ∃ y ∈ H.lat s' 1, u - M.d 0 y ∈ Submodule.span s' (t : Set (M.X 0))
  succ : ∀ s, Fg s → H.s₀ ≤ s → ∀ i (t₁ : Finset (M.X i)), ∃ s', Fg s' ∧ s ≤ s' ∧
    ∃ t : Finset (M.X (i + 1)), ∀ u ∈ H.lat s (i + 1),
      M.d i u ∈ Submodule.span s (t₁ : Set (M.X i)) →
        ∃ y ∈ H.lat s' (i + 2), u - M.d (i + 1) y ∈ Submodule.span s' (t : Set (M.X (i + 1)))

/- The map given by finitely many elements. -/
noncomputable def ofFinset {X : Type v} [AddCommGroup X] [Module A X] (t : Finset X) :
    (Fin t.card → A) →ₗ[A] X := Fintype.linearCombination A fun j => (t.equivFin.symm j : X)

private theorem ofFinset_mem {X : Type v} [AddCommGroup X] [Module A X] (t : Finset X)
    {s : Subring A}
    {v : Fin t.card → A} (hv : v ∈ pow s t.card) :
    ofFinset t v ∈ Submodule.span s (t : Set X) := by
  rw [ofFinset, Fintype.linearCombination_apply]
  exact sum_mem fun j _ => Submodule.smul_mem _ (⟨v j, hv j⟩ : s)
    (Submodule.subset_span (t.equivFin.symm j).2)

private theorem exists_ofFinset {X : Type v} [AddCommGroup X] [Module A X] (t : Finset X)
    {s : Subring A}
    {x : X} (hx : x ∈ Submodule.span s (t : Set X)) : ∃ v ∈ pow s t.card, ofFinset t v = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    refine ⟨Pi.single (t.equivFin ⟨x, hx⟩) 1, fun j => ?_, ?_⟩
    · by_cases h : j = t.equivFin ⟨x, hx⟩
      · subst h; rw [Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _
    · rw [ofFinset, Fintype.linearCombination_apply_single]; simp
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ h h' =>
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨w, hw, rfl⟩ := h'
    exact ⟨v + w, add_mem hv hw, map_add _ _ _⟩
  | smul c x _ h =>
    obtain ⟨v, hv, rfl⟩ := h
    exact ⟨c • v, Submodule.smul_mem _ c hv, map_smul (ofFinset t) (c : A) v⟩

/- The first step: under the finiteness condition, finitely many elements generate the last form
modulo boundaries, over one finitely generated subring. -/
private theorem Forms.Star.exists_generators {H : Forms M} (hH : H.Star) : ∃ (s : Subring A)
    (t : Finset (M.X 0)), Fg s ∧ H.s₀ ≤ s ∧ (t : Set (M.X 0)) ⊆ H.lat s 0 ∧
      ∀ u ∈ H.lat s 0, ∃ y ∈ H.lat s 1, ∃ v ∈ pow s t.card, M.d 0 y - ofFinset t v = u := by
  obtain ⟨s', hs', h, t, ht⟩ := hH.top H.s₀ H.fg le_rfl
  obtain ⟨s, hs, hs's, hts⟩ := (H.isForm h 0).exists_subset_ext hs' t
  have hlat : ∀ i, ext s (H.lat s' i) = H.lat s i := fun i => ext_ext hs's _
  rw [hlat] at hts
  refine ⟨s, t, hs, h.trans hs's, hts, fun u hu => ?_⟩
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, hy, h1⟩ := ht u (by rw [Forms.lat, ext_self]; exact hu)
    obtain ⟨v, hv, h2⟩ := exists_ofFinset t
      (span_mono_ring hs's subset_rfl h1)
    exact ⟨y, H.lat_mono hs's hy, -v, neg_mem hv, by
      rw [map_neg, h2, sub_neg_eq_add, add_sub_cancel]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ h h' =>
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    obtain ⟨b, hb, w, hw, rfl⟩ := h'
    exact ⟨a + b, add_mem ha hb, v + w, add_mem hv hw, by rw [map_add, map_add]; abel⟩
  | smul c x _ h =>
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    refine ⟨c • a, Submodule.smul_mem _ c ha, c • v, Submodule.smul_mem _ c hv, ?_⟩
    rw [smul_sub]
    congr 1
    · exact map_smul (M.d 0) (c : A) a
    · exact map_smul (ofFinset t) (c : A) v

/- Over a Noetherian ring the preimage of a finitely generated module under an injection is
finitely generated. -/
private theorem fg_comap {R N N' : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup N]
    [Module R N]
    [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N') (hg : Function.Injective g)
    {P : Submodule R N'} (hP : P.FG) : (P.comap g).FG := by
  have : IsNoetherian R P := isNoetherian_of_fg_of_noetherian P hP
  have h := (IsNoetherian.noetherian (((P.comap g).map g).comap P.subtype)).map P.subtype
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr (Submodule.map_comap_le g P)] at h
  exact Submodule.fg_of_fg_map_injective g hg h

private theorem pow_fg (s : Subring A) (m : ℕ) : (pow s m).FG := by
  let e : (Fin m → s) →ₗ[s] pow s m :=
    { toFun := fun v => ⟨fun j => v j, fun j => (v j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective e fun v =>
    ⟨fun j => ⟨v.1 j, v.2 j⟩, rfl⟩)

section Attach

variable {H : Forms M} {s : Subring A} {t : Finset (M.X 0)}

/- The form of the last module of the complex with the generators attached. -/
private noncomputable def pairForm (H : Forms M) (s : Subring A) (t : Finset (M.X 0)) :
    Submodule s (ModSeq.pairs M (ofFinset t)) :=
  ((H.lat s 1).prod (pow s t.card)).comap ((ModSeq.pairs M (ofFinset t)).subtype.restrictScalars s)

/- The forms of the complex with the generators attached. -/
private noncomputable def Forms.attach (H : Forms M) (hs : Fg s) (h : H.s₀ ≤ s)
    (ht : (t : Set (M.X 0)) ⊆ H.lat s 0)
    (hgen : ∀ u ∈ H.lat s 0, ∃ y ∈ H.lat s 1, ∃ v ∈ pow s t.card, M.d 0 y - ofFinset t v = u) :
    Forms (ModSeq.attach M (ofFinset t)) where
  s₀ := s
  fg := hs
  L
    | 0 => pairForm H s t
    | i + 1 => H.lat s (i + 2)
  form
    | 0 => by
      have hd : ∀ x ∈ H.lat s 1, M.d 0 x ∈ H.lat s 0 := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx => exact le_ext _ (H.d_mem 0 x hx)
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul c x _ hx =>
          rw [show M.d 0 (c • x) = c • M.d 0 x from map_smul (M.d 0) (c : A) x]
          exact Submodule.smul_mem _ c hx
      refine IsForm.ker ((M.d 0).coprod (-ofFinset t)) ((H.isForm h 1).prod (isForm_pow s t.card))
        (H.isForm h 0) (fun x hx => ?_) fun u hu => ?_
      · rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
        exact sub_mem (hd _ hx.1) ((Submodule.span_le.mpr ht) (ofFinset_mem t hx.2))
      · obtain ⟨y, hy, v, hv, e⟩ := hgen u hu
        refine ⟨(y, v), ⟨hy, hv⟩, ?_⟩
        rw [LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, e]
    | i + 1 => H.isForm h (i + 2)
  d_mem := by
    have hd : ∀ i, ∀ x ∈ H.lat s (i + 1), M.d i x ∈ H.lat s i := fun i x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact le_ext _ (H.d_mem i x hx)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [show M.d i (c • x) = c • M.d i x from map_smul (M.d i) (c : A) x]
        exact Submodule.smul_mem _ c hx
    rintro (_ | i) x hx
    · exact ⟨hd 1 x hx, zero_mem _⟩
    · exact hd (i + 2) x hx

variable {hs : Fg s} {h : H.s₀ ≤ s} {ht : (t : Set (M.X 0)) ⊆ H.lat s 0}
  {hgen : ∀ u ∈ H.lat s 0, ∃ y ∈ H.lat s 1, ∃ v ∈ pow s t.card, M.d 0 y - ofFinset t v = u}

private theorem mem_attach_lat {s' : Subring A} (hs' : s ≤ s') {p : ModSeq.pairs M (ofFinset t)}
    (hp : p ∈ (H.attach hs h ht hgen).lat s' 0) : p.1.1 ∈ H.lat s' 1 ∧ p.1.2 ∈ pow s' t.card := by
  have hle : (H.attach hs h ht hgen).lat s' 0 ≤ pairForm H s' t := by
    refine Submodule.span_le.mpr fun p hp => ?_
    have hp : p ∈ pairForm H s t := hp
    exact ⟨H.lat_mono hs' hp.1, fun j => hs' (hp.2 j)⟩
  exact hle hp

private theorem mem_attach_lat_succ {s' : Subring A} (hs' : s ≤ s') (i : ℕ) (x : M.X (i + 2)) :
    (show (ModSeq.attach M (ofFinset t)).X (i + 1) from x) ∈
      (H.attach hs h ht hgen).lat s' (i + 1) ↔ x ∈ H.lat s' (i + 2) :=
  SetLike.ext_iff.mp (ext_ext hs' (H.L (i + 2))) x

/- The finiteness condition passes to the complex with the generators attached. -/
private theorem Forms.Star.attach (hH : H.Star) : (H.attach hs h ht hgen).Star := by
  classical
  constructor
  · intro s₁ hs₁ h₁
    obtain ⟨s₂, hs₂, h₂, t', ht'⟩ := hH.succ s₁ hs₁ (h.trans h₁) 0 t
    -- the pairs with bounded components form a finitely generated module
    let Q : Submodule s₂ (ModSeq.pairs M (ofFinset t)) :=
      ((Submodule.span s₂ (t' : Set (M.X 1))).prod (pow s₂ t.card)).comap
        ((ModSeq.pairs M (ofFinset t)).subtype.restrictScalars s₂)
    have hQ : Q.FG := by
      have := hs₂.noetherian
      exact fg_comap _ Subtype.val_injective
        (Submodule.FG.prod (sb := Submodule.span s₂ (t' : Set (M.X 1)))
        ⟨t', rfl⟩ (pow_fg s₂ t.card))
    obtain ⟨t'', ht''⟩ := hQ
    refine ⟨s₂, hs₂, h₂, t'', fun u hu => ?_⟩
    obtain ⟨hu₁, hu₂⟩ := mem_attach_lat h₁ hu
    obtain ⟨y, hy, hy'⟩ := ht' u.1.1 hu₁ (by
      rw [(ModSeq.mem_pairs M _).mp u.2]; exact ofFinset_mem t hu₂)
    refine ⟨y, (mem_attach_lat_succ (h₁.trans h₂) 0 y).mpr hy, ?_⟩
    change _ ∈ Submodule.span s₂ (t'' : Set (ModSeq.pairs M (ofFinset t)))
    rw [ht'']
    refine ⟨hy', ?_⟩
    change u.1.2 - 0 ∈ _
    rw [sub_zero]
    exact fun j => h₂ (hu₂ j)
  · rintro s₁ hs₁ h₁ (_ | i) t₁
    · let t₁' : Finset (ModSeq.pairs M (ofFinset t)) := t₁
      obtain ⟨s₂, hs₂, h₂, t', ht'⟩ := hH.succ s₁ hs₁ (h.trans h₁) 1
        (t₁'.image fun p => p.1.1)
      refine ⟨s₂, hs₂, h₂, t', fun u hu hu' => ?_⟩
      obtain ⟨y, hy, hy'⟩ := ht' u ((mem_attach_lat_succ h₁ 0 u).mp hu) (by
        have key : ∀ p ∈ Submodule.span s₁ (t₁' : Set (ModSeq.pairs M (ofFinset t))),
            p.1.1 ∈ Submodule.span s₁ ((t₁'.image fun p => p.1.1 : Finset (M.X 1)) :
              Set (M.X 1)) := fun p hp => by
          induction hp using Submodule.span_induction with
          | mem p hp => exact Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp)))
          | zero => exact zero_mem _
          | add x y _ _ hx hy => exact add_mem hx hy
          | smul c x _ hx => exact Submodule.smul_mem _ c hx
        exact key _ hu')
      exact ⟨y, (mem_attach_lat_succ (h₁.trans h₂) 1 y).mpr hy, hy'⟩
    · obtain ⟨s₂, hs₂, h₂, t', ht'⟩ := hH.succ s₁ hs₁ (h.trans h₁) (i + 2) t₁
      refine ⟨s₂, hs₂, h₂, t', fun u hu hu' => ?_⟩
      obtain ⟨y, hy, hy'⟩ := ht' u ((mem_attach_lat_succ h₁ (i + 1) u).mp hu) hu'
      exact ⟨y, (mem_attach_lat_succ (h₁.trans h₂) (i + 2) y).mpr hy, hy'⟩

end Attach

/- A module with a finitely generated form over a finitely generated subring is finite and
projective. -/
private theorem IsForm.finite_projective {X : Type v} [AddCommGroup X] [Module A X] {s : Subring A}
    (hs : Fg s) {L : Submodule s X} (hL : IsForm s L) (hfg : L.FG) :
    Module.Finite A X ∧ Module.Projective A X := by
  have := hs.noetherian
  have := hL.flat
  have : Module.Finite s L := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation s L := Module.finitePresentation_of_finite s L
  have : Module.Projective s L := Module.Flat.projective_of_finitePresentation
  exact ⟨Module.Finite.equiv hL.base.equiv, Module.Projective.of_equiv hL.base.equiv⟩

/- If every element of a form is the sum of a value of `φ` and a value of `d`, then so is every
element of the module. -/
private theorem generates_of_form {X Y Z : Type v} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y]
    [AddCommGroup Z] [Module A Z] {s : Subring A} {L : Submodule s X} (hL : IsForm s L)
    (φ : Y →ₗ[A] X) (d : Z →ₗ[A] X) (h : ∀ u ∈ L, ∃ v y, u = φ v + d y) (x : X) :
    ∃ v y, x = φ v + d y := by
  have hmem : ∀ x : X, x ∈ LinearMap.range φ ⊔ LinearMap.range d := fun x => by
    obtain ⟨z, rfl⟩ := hL.base.equiv.surjective x
    induction z with
    | add z z' h h' => rw [map_add]; exact add_mem h h'
    | tmul c u =>
      rw [IsBaseChange.equiv_tmul]
      obtain ⟨v, y, e⟩ := h u u.2
      refine Submodule.smul_mem _ c ?_
      change (u : X) ∈ _
      rw [e]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨y, rfl⟩
  obtain ⟨_, ⟨v, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.mp (hmem x)
  exact ⟨v, y, e.symm⟩

/- **Finite projective resolutions from forms.** -/
private theorem Forms.Star.exists_resolution (l : ℕ) : ∀ (M : ModSeq A) (H : Forms M), H.Star →
    (∀ i, l < i → Subsingleton (M.X i)) → ∃ P : ModSeq A,
      (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
      (∀ i, l < i → Subsingleton (P.X i)) ∧ Nonempty (ModSeq.QIso P M) := by
  induction l with
  | zero =>
    intro M H hH h0
    refine ⟨M, fun i => ?_, h0, ⟨⟨fun _ => LinearMap.id, fun _ _ => rfl,
      fun i y hy => ⟨y, hy, 0, by simp⟩, fun i p _ ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩⟩⟩
    cases i with
    | zero =>
      obtain ⟨s, hs, h, t, ht⟩ := hH.top H.s₀ H.fg le_rfl
      refine (H.isForm h 0).finite_projective hs ?_
      have hle : H.lat s 0 ≤ Submodule.span s (t : Set (M.X 0)) := by
        refine Submodule.span_le.mpr fun u hu => ?_
        obtain ⟨y, -, hy⟩ := ht u (by rw [Forms.lat, ext_self]; exact hu)
        have := h0 1 Nat.one_pos
        rwa [Subsingleton.elim y 0, map_zero, sub_zero] at hy
      have := hs.noetherian
      have hN : IsNoetherian s (Submodule.span s (t : Set (M.X 0))) :=
        isNoetherian_of_fg_of_noetherian _ ⟨t, rfl⟩
      have h1 := (hN.noetherian ((H.lat s 0).comap (Submodule.subtype _))).map (Submodule.subtype _)
      rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hle] at h1
    | succ i =>
      have := h0 (i + 1) (Nat.succ_pos i)
      exact ⟨inferInstance, inferInstance⟩
  | succ l ih =>
    intro M H hH h0
    obtain ⟨s, t, hs, h, ht, hgen⟩ := hH.exists_generators
    -- the generators generate the last module modulo boundaries
    have hφ := generates_of_form (H.isForm h 0) (ofFinset t) (M.d 0) fun u hu => by
      obtain ⟨y, -, v, -, e⟩ := hgen u hu
      exact ⟨-v, y, by rw [← e, map_neg]; abel⟩
    obtain ⟨P, hP, hP0, ⟨q⟩⟩ := ih (ModSeq.attach M (ofFinset t)) (H.attach hs h ht hgen) hH.attach
      fun i hi => by
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact h0 (i + 2) (by omega)
    refine ⟨_, fun i => ?_, fun i hi => ?_, ⟨q.extend hφ⟩⟩
    · cases i with
      | zero =>
        exact ⟨(inferInstance : Module.Finite A (Fin t.card → A)),
          (inferInstance : Module.Projective A (Fin t.card → A))⟩
      | succ i => exact hP i
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hP0 i (by omega)

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

end

@[expose] public section

/-! ## Finite projective resolutions from bounded families

A *lattice* in a module over a commutative ring `A` is a flat form over a finitely generated
subring. It singles out the families that lie in one of its extensions to finitely generated
subrings. Let a bounded complex whose last module is zero have lattices that the differentials
respect. It has a finite projective resolution if every such family whose differential is bounded
over `A` is bounded over `A`, up to the differential of such a family. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

open ProductCriterion BoundedFamily

universe v w

/- A flat form of a module over a finitely generated subring. -/
structure Lattice (A : Type v) [CommRing A] (X : Type w) [AddCommGroup X] [Module A X] where
  /- The subring. -/
  s : Subring A
  fg : Fg s
  /- The flat form. -/
  L : Submodule s X
  form : IsForm s L

variable {A : Type v} [CommRing A] {X : Type w} [AddCommGroup X] [Module A X]

/- The family lies in the extension of the lattice to a finitely generated subring. -/
def Lattice.BddFam (Λ : Lattice A X) {I : Type*} (x : I → X) : Prop :=
  ∃ s', Fg s' ∧ Λ.s ≤ s' ∧ ∀ i, x i ∈ ext s' Λ.L

private theorem isForm_of_subsingleton [Subsingleton X] (s : Subring A) (L : Submodule s X) :
    IsForm s L := by
  have : Subsingleton L := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨inferInstance, IsBaseChange.of_equiv (LinearEquiv.ofBijective
    ((L.subtype : L →ₗ[s] X).liftBaseChange A) ⟨fun a b _ => Subsingleton.elim _ _, fun b =>
      ⟨0, Subsingleton.elim _ _⟩⟩) fun _ => Subsingleton.elim _ _⟩

private theorem fg_bot : Fg (Subring.closure (∅ : Set A)) := ⟨∅, by simp⟩

private theorem exists_common (l : ℕ) (s : ℕ → Subring A) (hs : ∀ i, Fg (s i)) :
    ∃ s₀, Fg s₀ ∧ ∀ i < l, s i ≤ s₀ := by
  induction l with
  | zero => exact ⟨_, fg_bot, fun i hi => by omega⟩
  | succ l ih =>
    obtain ⟨s₀, h, hle⟩ := ih
    refine ⟨s₀ ⊔ s l, h.sup (hs l), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
    · exact (hle i h1).trans le_sup_left
    · exact le_sup_right

/- **Finite projective resolutions from lattices.** Let `M` be a complex with lattices that the
differentials respect, with `M 0 = 0` and `M i = 0` for `i > l`. Suppose that every family in an
extension of a lattice whose differential is bounded over `A` is bounded over `A`, up to the
differential of a family in an extension of a lattice. Then `M` receives a quasi-isomorphism from a
complex of finite projective modules that vanishes in the degrees above `l`. -/
theorem exists_resolution_of_lattices (l : ℕ) (M : ModSeq A) (Λ : ∀ i, Lattice A (M.X i))
    (hd : ∀ i, (Λ i).BddFam fun x : (Λ (i + 1)).L => M.d i x)
    (hstar : ∀ (I : Type v) (i : ℕ) (x : I → M.X (i + 1)), (Λ (i + 1)).BddFam x →
      Bdd (⊤ : Subring A) (fun j => M.d i (x j)) → ∃ y : I → M.X (i + 2), (Λ (i + 2)).BddFam y ∧
        Bdd (⊤ : Subring A) fun j => x j - M.d (i + 1) (y j))
    (h0 : Subsingleton (M.X 0)) (hl : ∀ i, l < i → Subsingleton (M.X i)) :
    ∃ P : ModSeq A, (∀ i, Module.Finite A (P.X i) ∧ Module.Projective A (P.X i)) ∧
      (∀ i, l < i → Subsingleton (P.X i)) ∧ Nonempty (ModSeq.QIso P M) := by
  choose r hr hΛr hdr using hd
  obtain ⟨s₁, hs₁, hle₁⟩ := exists_common (l + 1) (fun i => (Λ i).s) fun i => (Λ i).fg
  obtain ⟨s₂, hs₂, hle₂⟩ := exists_common (l + 1) r hr
  let s₀ := s₁ ⊔ s₂
  have hΛ : ∀ i, i ≤ l → (Λ i).s ≤ s₀ := fun i hi => (hle₁ i (by omega)).trans le_sup_left
  let H : Forms M :=
    { s₀ := s₀
      fg := hs₁.sup hs₂
      L := fun i => ext s₀ (Λ i).L
      form := fun i => by
        by_cases hi : i ≤ l
        · exact (Λ i).form.ext (hΛ i hi)
        · have := hl i (by omega)
          exact isForm_of_subsingleton _ _
      d_mem := fun i x hx => by
        by_cases hi : i + 1 ≤ l
        · induction hx using Submodule.span_induction with
          | mem x hx =>
            exact mem_ext_of_le ((hle₂ i (by omega)).trans le_sup_right) (hdr i ⟨x, hx⟩)
          | zero => rw [map_zero]; exact zero_mem _
          | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
          | smul c x _ hx =>
            rw [show M.d i (c • x) = c • M.d i x from map_smul (M.d i) (c : A) x]
            exact Submodule.smul_mem _ c hx
        · have := hl (i + 1) (by omega)
          rw [Subsingleton.elim x 0, map_zero]
          exact zero_mem _ }
  have hlat : ∀ s, s₀ ≤ s → ∀ i, H.lat s i = ext s (Λ i).L := fun s hs i => ext_ext hs _
  have hH : H.Star := by
    classical
    constructor
    · intro s hs h
      exact ⟨s, hs, le_rfl, ∅, fun u _ => ⟨0, zero_mem _, by
        rw [Subsingleton.elim (u - M.d 0 0) 0]; exact zero_mem _⟩⟩
    · intro s hs h i t₁
      let I : Type v := {u : M.X (i + 1) // u ∈ H.lat s (i + 1) ∧
        M.d i u ∈ Submodule.span s (t₁ : Set (M.X i))}
      by_cases hi : i + 1 ≤ l
      · obtain ⟨F, hF⟩ := hs
        obtain ⟨y, ⟨s', hs', -, hy⟩, F', t', -, hxy⟩ := hstar I i Subtype.val
          ⟨s, ⟨F, hF⟩, (hΛ _ hi).trans h, fun u =>
            (SetLike.ext_iff.mp (hlat s h (i + 1)) _).mp u.2.1⟩
          ⟨F, t₁, fun _ _ => trivial, fun u => span_mono_ring hF.le subset_rfl u.2.2⟩
        refine ⟨s ⊔ s' ⊔ Subring.closure (F' : Set A), ((Fg.sup ⟨F, hF⟩ hs').sup ⟨F', rfl⟩),
          le_sup_left.trans le_sup_left, t', fun u hu hu' => ⟨y ⟨u, hu, hu'⟩, ?_, ?_⟩⟩
        · rw [hlat _ (h.trans (le_sup_left.trans le_sup_left))]
          exact mem_ext_of_le (le_sup_right.trans le_sup_left) (hy _)
        · exact span_mono_ring le_sup_right subset_rfl (hxy ⟨u, hu, hu'⟩)
      · have := hl (i + 1) (by omega)
        exact ⟨s, hs, le_rfl, ∅, fun u _ _ => ⟨0, zero_mem _, by
          rw [Subsingleton.elim (u - M.d (i + 1) 0) 0]; exact zero_mem _⟩⟩
  exact Forms.Star.exists_resolution l M H hH hl

/- **Lattices in retracts.** Let `N` be a retract of a module `X` with a lattice that the projector
respects. Then `N` has a lattice for which a family is bounded if and only if its image in `X` is.
-/
theorem Lattice.exists_retract (Λ : Lattice A X) {N : Type*} [AddCommGroup N] [Module A N]
    (a : X →ₗ[A] N) (b : N →ₗ[A] X) (hab : ∀ n, a (b n) = n)
    (hba : Λ.BddFam fun x : Λ.L => b (a x)) :
    ∃ Λ' : Lattice A N, ∀ {I : Type*} (x : I → N), Λ'.BddFam x ↔ Λ.BddFam fun i => b (x i) := by
  obtain ⟨s, hs, hΛs, hL⟩ := hba
  let M : Submodule s X := ext s Λ.L
  have hM : IsForm s M := Λ.form.ext hΛs
  have hbaM : ∀ x ∈ M, b (a x) ∈ M := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hL ⟨x, hx⟩
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [show b (a (c • x)) = c • b (a x) by
        rw [show a (c • x) = c • a x from map_smul a (c : A) x]; exact map_smul b (c : A) _]
      exact Submodule.smul_mem _ c hx
  let L' : Submodule s N := M.comap (b.restrictScalars s)
  let a₀ : M →ₗ[s] L' := ((a.restrictScalars s) ∘ₗ M.subtype).codRestrict L' fun x => hbaM x x.2
  let b₀ : L' →ₗ[s] M := ((b.restrictScalars s) ∘ₗ L'.subtype).codRestrict M fun x => x.2
  have hab₀ : a₀ ∘ₗ b₀ = LinearMap.id := LinearMap.ext fun n => Subtype.ext (hab n)
  have := hM.flat
  have hform : IsForm s L' := by
    refine ⟨Module.Flat.of_retract b₀ a₀ hab₀, IsBaseChange.of_equiv (LinearEquiv.ofBijective
      ((L'.subtype : L' →ₗ[s] N).liftBaseChange A) ⟨?_, fun n => ?_⟩) fun x =>
        (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)⟩
    · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
      have h1 : ∀ z, hM.base.equiv (b₀.lTensor A z) =
          b ((L'.subtype : L' →ₗ[s] N).liftBaseChange A z) := fun z => by
        induction z with
        | add z z' h h' => simp only [map_add, h, h']
        | tmul c x =>
          rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, LinearMap.liftBaseChange_tmul,
            map_smul]
          rfl
      have h2 : b₀.lTensor A z = 0 := hM.base.equiv.injective (by
        rw [h1, map_zero, show (L'.subtype : L' →ₗ[s] N).liftBaseChange A z = 0 from hz, map_zero])
      have h3 : a₀.lTensor A (b₀.lTensor A z) = z := by
        rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hab₀, LinearMap.lTensor_id]; rfl
      rw [← h3, h2, map_zero]
    · have h1 : ∀ x : X, a x ∈ LinearMap.range ((L'.subtype : L' →ₗ[s] N).liftBaseChange A) := by
        intro x
        obtain ⟨z, rfl⟩ := hM.base.equiv.surjective x
        induction z with
        | add z z' h h' => rw [map_add, map_add]; exact add_mem h h'
        | tmul c x =>
          rw [IsBaseChange.equiv_tmul, map_smul]
          refine Submodule.smul_mem _ c ⟨1 ⊗ₜ[s] a₀ x, ?_⟩
          rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl
      obtain ⟨z, hz⟩ := h1 (b n)
      exact ⟨z, hz.trans (hab n)⟩
  refine ⟨⟨s, hs, L', hform⟩, fun {I} x => ⟨?_, ?_⟩⟩
  · rintro ⟨s', hs', h, hx⟩
    refine ⟨s', hs', hΛs.trans h, fun i => ?_⟩
    have key : ∀ y ∈ ext s' L', b y ∈ ext s' Λ.L := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => exact mem_ext_of_le h hy
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy =>
        rw [show b (c • y) = c • b y from map_smul b (c : A) y]
        exact Submodule.smul_mem _ c hy
    exact key _ (hx i)
  · rintro ⟨s', hs', h, hx⟩
    refine ⟨s ⊔ s', hs.sup hs', le_sup_left, fun i => ?_⟩
    have key : ∀ y ∈ ext (s ⊔ s') Λ.L, a y ∈ ext (s ⊔ s') L' := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y hy => exact le_ext _ (hbaM y (le_ext _ hy))
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy =>
        rw [show a (c • y) = c • a y from map_smul a (c : A) y]
        exact Submodule.smul_mem _ c hy
    have := key _ (mem_ext_of_le le_sup_right (hx i))
    rwa [hab] at this

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SubringLattice

end
