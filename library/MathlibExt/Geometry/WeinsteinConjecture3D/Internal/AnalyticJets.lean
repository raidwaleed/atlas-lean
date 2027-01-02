/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.BranchSlopes
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Countable covers and analytic equations

A set of parameters is `Sloped` if countably many sets cover it, relative to each of which a
function has the prescribed derivative. At a zero of an analytic map that does not vanish near this
point, some iterated derivative of the map vanishes and has nonzero differential. Hence countably
many sets, one for each order of derivatives, cover the zeros of this kind.
-/

@[expose] public section

open Filter Set Topology Module
open scoped ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

/- A set of parameters covered by countably many pieces with the prescribed slopes. -/
def Sloped (f d : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∃ C : Set (Set ℝ), C.Countable ∧ U ⊆ ⋃₀ C ∧ ∀ S ∈ C, ∀ x ∈ S, HasDerivWithinAt f (d x) S x

namespace Sloped

variable {f d : ℝ → ℝ} {U V : Set ℝ}

/- A countable cover with the prescribed derivatives on a closed ray gives branch slopes
there. -/
theorem branches {a : ℝ} (h : Sloped f d (Ici a)) : HasBranchSlopes f d a := by
  obtain ⟨C, hC, hc, hd⟩ := h
  obtain ⟨S, hS, -⟩ := hc (show a ∈ Ici a from le_rfl)
  obtain ⟨s, rfl⟩ := hC.exists_eq_range ⟨S, hS⟩
  exact ⟨s, by simpa only [sUnion_range] using hc, fun n ↦ hd _ (mem_range_self n)⟩

/- One set suffices if the prescribed derivative exists within that set at every point. -/
theorem single (h : ∀ x ∈ U, HasDerivWithinAt f (d x) U x) : Sloped f d U := by
  exact ⟨{U}, countable_singleton _, by simp, by simpa using h⟩

/- On a singleton every prescribed slope is a derivative within the set. -/
theorem singleton (f d : ℝ → ℝ) (r : ℝ) : Sloped f d {r} := by
  apply single
  rintro x (rfl : x = r)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp

/- A subset of a set covered by countably many slope pieces is covered by the same pieces. -/
theorem mono (h : Sloped f d U) (hVU : V ⊆ U) : Sloped f d V := by
  obtain ⟨C, hC, hc, hd⟩ := h
  exact ⟨C, hC, hVU.trans hc, hd⟩

/- Two sets with the same prescribed slopes have a union with those slopes. -/
theorem union (hU : Sloped f d U) (hV : Sloped f d V) : Sloped f d (U ∪ V) := by
  obtain ⟨C, hC, hc, hd⟩ := hU
  obtain ⟨D, hD, hd', he⟩ := hV
  refine ⟨C ∪ D, hC.union hD, ?_, ?_⟩
  · rw [sUnion_union]
    exact union_subset_union hc hd'
  · rintro S (h | h)
    · exact hd S h
    · exact he S h

/- A countable union of sets admitting countable slope covers has such a cover. -/
theorem iUnion {ι : Type*} [Countable ι] {A : ι → Set ℝ} (h : ∀ i, Sloped f d (A i)) :
    Sloped f d (⋃ i, A i) := by
  choose C hC hc hd using h
  refine ⟨⋃ i, C i, countable_iUnion hC, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    obtain ⟨S, hS, hrS⟩ := hc i hi
    exact ⟨S, mem_iUnion.mpr ⟨i, hS⟩, hrS⟩
  · intro S hS
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    exact hd i S hi

/- In a second-countable space, countable slope covers of the parameter images near each point
give a countable slope cover of the whole image. -/
theorem of_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {t : X → ℝ}
    {S : Set X} (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, Sloped f d (t '' (S ∩ U))) :
    Sloped f d (t '' S) := by
  choose U hU hs using h
  have hL : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨T, hT, hh⟩ := hL.elim_nhds_subcover' U hU
  have : Countable T := hT
  refine (iUnion fun x : T ↦ hs x.val x.val.property).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hh hx)
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, x, ⟨hx, hxy⟩, rfl⟩

end Sloped

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {P : X → Y} {x : X}

private theorem flat_zero (h : AnalyticAt ℝ P x) (hf : ∀ n, iteratedFDeriv ℝ n P x = 0) :
    ∀ᶠ y in 𝓝 x, P y = 0 := by
  obtain ⟨p, r, hp⟩ := h
  have hcoeff : ∀ (n : ℕ) (v : X), p n (fun _ ↦ v) = 0 := by
    intro n v
    have he := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ v)
    rw [hf n, zero_apply, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by positivity)
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  have hy' := hp.hasSum_sub hy
  simp only [hcoeff] at hy'
  exact hy'.unique hasSum_zero

/- If an analytic map into a complete space vanishes at a point but not on any neighbourhood,
some iterated derivative there vanishes and has nonzero differential. -/
theorem analytic_jet (h : AnalyticAt ℝ P x) (hz : P x = 0) (hne : ¬ ∀ᶠ y in 𝓝 x, P y = 0) :
    ∃ n : ℕ, iteratedFDeriv ℝ n P x = 0 ∧ fderiv ℝ (iteratedFDeriv ℝ n P) x ≠ 0 := by
  by_contra! hf
  apply hne
  apply flat_zero h
  intro n
  induction n with
  | zero => rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hz, map_zero]
  | succ n ih =>
    ext v
    rw [iteratedFDeriv_succ_apply_left, hf n ih]
    simp

/- All iterated derivatives of a map analytic at a point with complete target are analytic
there. -/
theorem analytic_iterated (h : AnalyticAt ℝ P x) (n : ℕ) :
    AnalyticAt ℝ (iteratedFDeriv ℝ n P) x := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ X Y).symm.analyticAt _).comp h
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ X) Y).symm
    exact (e.toContinuousLinearEquiv.analyticAt _).comp ih.fderiv

omit [CompleteSpace Y] in
/- A nonzero continuous linear map of real normed spaces remains nonzero after composition with a
suitable continuous real linear functional. -/
theorem exists_scalar_projection {A : X →L[ℝ] Y} (hA : A ≠ 0) :
    ∃ B : Y →L[ℝ] ℝ, B.comp A ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  obtain ⟨B, -, hB⟩ := exists_dual_vector ℝ (A v) (norm_ne_zero_iff.mpr hv)
  refine ⟨B, fun h ↦ ?_⟩
  have he : B (A v) = 0 := DFunLike.congr_fun h v
  exact (norm_ne_zero_iff.mpr hv) (by simpa using hB.symm.trans he)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
