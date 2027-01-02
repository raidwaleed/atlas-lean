/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.PartitionOfUnity
/-!
# Collars of locally collared compact sets

Let `X` be a normal paracompact Hausdorff space, `C ⊆ X` and `K ⊆ C` a compact set that is locally
collared in `C`: near every point of `K` there is a chart of `X` with values in `ℝⁿ` that takes `C`
to a half space and `K` to its boundary hyperplane. Then `K` is collared in `C`: there is a
continuous injection `K × [0, 1] → C` that extends the inclusion of `K × {0}`.
The theorem is due to M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75
(1962), and is formalized here for compact sets and charts of the whole space.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Topology.Annulus.Internal

variable {n : ℕ} [NeZero n]

-- The projection of `ℝⁿ` to the coordinate hyperplane `x₀ = 0`.
@[nolint docBlame]
noncomputable def flatten (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - y 0 • EuclideanSpace.single 0 1

-- The first coordinate of a flattened vector vanishes.
theorem flatten_apply_zero (y : EuclideanSpace ℝ (Fin n)) : flatten y 0 = 0 := by
  simp [flatten]

-- The first coordinate after a translation along the first axis.
theorem add_smul_single_apply_zero (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (y + t • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) 0 = y 0 + t := by
  simp

-- The reflection of `ℝⁿ` in the coordinate hyperplane `x₀ = 0`.
@[nolint docBlame]
noncomputable def reflectFirst : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin n) (1 : ℝ))ᗮ.reflection

-- The reflection in the hyperplane `x₀ = 0` in coordinates.
theorem reflectFirst_apply (y : EuclideanSpace ℝ (Fin n)) :
    reflectFirst y = y + (-(2 * y 0)) • EuclideanSpace.single 0 1 := by
  rw [reflectFirst, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [EuclideanSpace.inner_single_left, PiLp.norm_single]
  simp
  module

-- The identity for a positive sign, the reflection in the first coordinate for a negative one.
@[nolint docBlame]
noncomputable def signMap (σ : Bool) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if σ then .refl ℝ _ else reflectFirst

-- The sign map is an involution.
theorem signMap_signMap (σ : Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signMap σ (signMap σ x) = x := by
  cases σ
  · exact Submodule.reflection_reflection _ x
  · rfl

-- Flattening forgets translations along the first axis.
theorem flatten_add_smul (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    flatten (y + t • EuclideanSpace.single 0 1) = flatten y := by
  rw [flatten, add_smul_single_apply_zero, flatten, add_smul]
  abel

-- A vector is the sum of its flattening and its first coordinate.
theorem flatten_add_self (y : EuclideanSpace ℝ (Fin n)) :
    flatten y + y 0 • EuclideanSpace.single 0 1 = y := by
  rw [flatten, sub_add_cancel]

-- Flattening fixes vectors with vanishing first coordinate.
theorem flatten_of_apply_zero {y : EuclideanSpace ℝ (Fin n)} (hy : y 0 = 0) : flatten y = y := by
  rw [flatten, hy, zero_smul, sub_zero]

-- Flattening is idempotent.
theorem flatten_flatten (y : EuclideanSpace ℝ (Fin n)) : flatten (flatten y) = flatten y :=
  flatten_of_apply_zero (flatten_apply_zero y)

-- Flattening is continuous.
theorem continuous_flatten :
    Continuous (flatten : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  unfold flatten
  fun_prop

-- The open cylinder about a point `q` of the hyperplane with the radius `r` that reaches from
-- height `-r` to height `r`.
@[nolint docBlame]
def flatCylinder (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖flatten y - q‖ < r ∧ |y 0| < r}

private theorem isOpen_flatCylinder (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsOpen (flatCylinder q r) := by
  have h1 : Continuous fun y : EuclideanSpace ℝ (Fin n) => ‖flatten y - q‖ :=
    (continuous_flatten.sub continuous_const).norm
  have h2 : Continuous fun y : EuclideanSpace ℝ (Fin n) => |y 0| := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

/-- The set `C × {0} ∪ K × [0, ∞)`: the set `C` with an open outer collar attached along `K`. -/
private def outerCollar {X : Type*} (C K : Set X) : Set (X × ℝ) :=
  {p | p.1 ∈ C ∧ p.2 = 0 ∨ p.1 ∈ K ∧ 0 ≤ p.2}

section Push

variable {X : Type*} [TopologicalSpace X] {C K : Set X}
  {h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} {q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
  {l : X → ℝ}

open Classical in
/-- The map that moves the points of `outerCollar C K` along the vertical lines of a chart: the
height `v` over the point `z` of `K` is replaced by `σ (l z) v`. -/
private noncomputable def collarPushFun (h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (l : X → ℝ) (σ : ℝ → ℝ → ℝ) (p : X × ℝ) : X × ℝ :=
  if p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r then
    (h.symm (flatten (h p.1) + (r * max (-σ (l (h.symm (flatten (h p.1)))) (p.2 - h p.1 0 / r)) 0) •
      EuclideanSpace.single 0 1), max (σ (l (h.symm (flatten (h p.1)))) (p.2 - h p.1 0 / r)) 0)
  else p

/-- The point of height `v` over a point `z` of the hyperplane, in the chart. -/
private noncomputable def collarPoint (h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (v : ℝ) : X × ℝ :=
  (h.symm (y + (r * max (-v) 0) • EuclideanSpace.single 0 1), max v 0)

private theorem collarPushFun_of_mem {σ : ℝ → ℝ → ℝ} {p : X × ℝ}
    (hp : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r) :
    collarPushFun h q r l σ p = collarPoint h r (flatten (h p.1))
      (σ (l (h.symm (flatten (h p.1)))) (p.2 - h p.1 0 / r)) :=
  ite_eq_left hp

private theorem collarPushFun_of_notMem {σ : ℝ → ℝ → ℝ} {p : X × ℝ}
    (hp : p.1 ∉ h.source ∩ h ⁻¹' flatCylinder q r) : collarPushFun h q r l σ p = p :=
  ite_eq_right hp

-- The data of a chart adapted to a pair `K ⊆ C`: over the cylinder about `q` of radius `r`, the set
-- `K` is the hyperplane `x₀ = 0` and `C` is the half space `0 ≤ x₀`.
@[nolint docBlame]
structure IsCollarChart (C K : Set X) (h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Prop where
  pos : 0 < r
  subset_target : flatCylinder q r ⊆ h.target
  mem_K_iff : ∀ x ∈ h.source, h x ∈ flatCylinder q r → (x ∈ K ↔ h x 0 = 0)
  mem_C_iff : ∀ x ∈ h.source, h x ∈ flatCylinder q r → (x ∈ C ↔ 0 ≤ h x 0)

namespace IsCollarChart

private theorem flatten_mem {y : EuclideanSpace ℝ (Fin n)} (hr : 0 < r)
    (hy : y ∈ flatCylinder q r) :
    flatten y ∈ flatCylinder q r := by
  refine ⟨?_, ?_⟩
  · rw [flatten_flatten]
    exact hy.1
  · rw [flatten_apply_zero, abs_zero]
    exact hr

variable (H : IsCollarChart C K h q r)

include H

private theorem add_smul_mem {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flatCylinder q r)
    (hy0 : y 0 = 0)
    {v : ℝ} (hv : -1 < v) :
    y + (r * max (-v) 0) • EuclideanSpace.single 0 1 ∈ flatCylinder q r := by
  refine ⟨?_, ?_⟩
  · rw [flatten_add_smul]
    exact hy.1
  · rw [add_smul_single_apply_zero, hy0, zero_add,
      abs_of_nonneg (mul_nonneg H.pos.le (le_max_right _ _))]
    have h1 : max (-v) 0 < 1 := max_lt (by linarith) one_pos
    calc r * max (-v) 0 < r * 1 := mul_lt_mul_of_pos_left h1 H.pos
      _ = r := mul_one r

private theorem collarPoint_fst_mem {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flatCylinder q r)
    (hy0 : y 0 = 0) {v : ℝ} (hv : -1 < v) :
    (collarPoint h r y v).1 ∈ h.source ∩ h ⁻¹' flatCylinder q r ∧
      h (collarPoint h r y v).1 = y + (r * max (-v) 0) • EuclideanSpace.single 0 1 := by
  have h1 := H.add_smul_mem hy hy0 hv
  have h2 := H.subset_target h1
  have h3 : h (h.symm (y + (r * max (-v) 0) • EuclideanSpace.single 0 1)) =
      y + (r * max (-v) 0) • EuclideanSpace.single 0 1 := h.right_inv h2
  refine ⟨⟨h.map_target h2, ?_⟩, h3⟩
  rw [mem_preimage]
  change h (h.symm (y + (r * max (-v) 0) • EuclideanSpace.single 0 1)) ∈ _
  rwa [h3]

private theorem collarPoint_mem {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flatCylinder q r)
    (hy0 : y 0 = 0) {v : ℝ} (hv : -1 < v) : collarPoint h r y v ∈ outerCollar C K := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := H.collarPoint_fst_mem hy hy0 hv
  rcases le_total v 0 with hv0 | hv0
  · refine Or.inl ⟨(H.mem_C_iff _ h1 h2).2 ?_, max_eq_right hv0⟩
    rw [h3, add_smul_single_apply_zero, hy0, zero_add]
    exact mul_nonneg H.pos.le (le_max_right _ _)
  · refine Or.inr ⟨(H.mem_K_iff _ h1 h2).2 ?_, le_max_right _ _⟩
    rw [h3, add_smul_single_apply_zero, hy0, max_eq_right (by linarith), mul_zero, zero_add]

-- The base point and the height of `collarPoint`.
private theorem collarPoint_coords {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flatCylinder q r)
    (hy0 : y 0 = 0) {v : ℝ} (hv : -1 < v) :
    flatten (h (collarPoint h r y v).1) = y ∧
      (collarPoint h r y v).2 - h (collarPoint h r y v).1 0 / r = v := by
  obtain ⟨-, h3⟩ := H.collarPoint_fst_mem hy hy0 hv
  refine ⟨by rw [h3, flatten_add_smul, flatten_of_apply_zero hy0], ?_⟩
  rw [h3, add_smul_single_apply_zero, hy0, zero_add, mul_div_cancel_left₀ _ H.pos.ne']
  change max v 0 - max (-v) 0 = v
  rcases le_total v 0 with hv0 | hv0
  · rw [max_eq_right hv0, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hv0, max_eq_right (by linarith)]
    ring

-- Every point of the outer collar over the chart is the `collarPoint` of its coordinates.
private theorem collarPoint_eq {p : X × ℝ} (hp : p ∈ outerCollar C K)
    (hps : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r) :
    collarPoint h r (flatten (h p.1)) (p.2 - h p.1 0 / r) = p ∧ -1 < p.2 - h p.1 0 / r := by
  have hr := H.pos
  rcases hp with ⟨hC, h0⟩ | ⟨hK, h0⟩
  · have h1 : 0 ≤ h p.1 0 := (H.mem_C_iff _ hps.1 hps.2).1 hC
    have h2 : 0 ≤ h p.1 0 / r := div_nonneg h1 hr.le
    have h3 : h p.1 0 / r < 1 := (div_lt_one hr).2 ((le_abs_self _).trans_lt hps.2.2)
    refine ⟨?_, by rw [h0]; linarith⟩
    rw [h0, zero_sub, collarPoint, neg_neg, max_eq_left h2, mul_div_cancel₀ _ hr.ne',
      flatten_add_self, h.left_inv hps.1, max_eq_right (by linarith), ← h0]
  · have h1 : h p.1 0 = 0 := (H.mem_K_iff _ hps.1 hps.2).1 hK
    refine ⟨?_, by rw [h1, zero_div]; linarith⟩
    rw [h1, zero_div, sub_zero, collarPoint, max_eq_right (by linarith), mul_zero, zero_smul,
      add_zero, flatten_of_apply_zero h1, h.left_inv hps.1, max_eq_left h0]

omit H in
-- The set of points of the source over the cylinder is open.
private theorem isOpen_cylinder : IsOpen (h.source ∩ h ⁻¹' flatCylinder q r) :=
  h.isOpen_inter_preimage (isOpen_flatCylinder q r)

-- Composition of two vertical moves.
private theorem collarPushFun_comp {σ σ' : ℝ → ℝ → ℝ} (hσ : ∀ a, -1 < a → ∀ x, -1 < σ (l x) a)
    {p : X × ℝ} (hp : p ∈ outerCollar C K) :
    collarPushFun h q r l σ' (collarPushFun h q r l σ p) =
      collarPushFun h q r l (fun a v => σ' a (σ a v)) p := by
  by_cases hps : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r
  · obtain ⟨-, h1⟩ := H.collarPoint_eq hp hps
    have h2 := flatten_mem H.pos hps.2
    have h3 := flatten_apply_zero (h p.1)
    have h4 := hσ _ h1 (h.symm (flatten (h p.1)))
    rw [collarPushFun_of_mem hps, collarPushFun_of_mem (H.collarPoint_fst_mem h2 h3 h4).1,
      collarPushFun_of_mem hps, (H.collarPoint_coords h2 h3 h4).1,
      (H.collarPoint_coords h2 h3 h4).2]
  · rw [collarPushFun_of_notMem hps, collarPushFun_of_notMem hps, collarPushFun_of_notMem hps]

private theorem collarPushFun_id {σ : ℝ → ℝ → ℝ} (hσ : ∀ x, ∀ a, σ (l x) a = a) {p : X × ℝ}
    (hp : p ∈ outerCollar C K) : collarPushFun h q r l σ p = p := by
  by_cases hps : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r
  · rw [collarPushFun_of_mem hps, hσ, (H.collarPoint_eq hp hps).1]
  · exact collarPushFun_of_notMem hps

private theorem collarPushFun_mem {σ : ℝ → ℝ → ℝ} (hσ : ∀ a, -1 < a → ∀ x, -1 < σ (l x) a)
    {p : X × ℝ}
    (hp : p ∈ outerCollar C K) : collarPushFun h q r l σ p ∈ outerCollar C K := by
  by_cases hps : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r
  · rw [collarPushFun_of_mem hps]
    exact H.collarPoint_mem (flatten_mem H.pos hps.2) (flatten_apply_zero _)
      (hσ _ (H.collarPoint_eq hp hps).2 _)
  · rwa [collarPushFun_of_notMem hps]

private theorem collarPushFun_of_mem_K {σ : ℝ → ℝ → ℝ} (hσ0 : ∀ v, σ 0 v = v)
    (hl : tsupport l ⊆ h.source ∩ h ⁻¹' flatCylinder q r) {x : X} (hx : x ∈ K) {u : ℝ}
    (hσu : 0 ≤ σ (l x) u) : collarPushFun h q r l σ (x, u) = (x, σ (l x) u) := by
  by_cases hps : x ∈ h.source ∩ h ⁻¹' flatCylinder q r
  · have h1 : h x 0 = 0 := (H.mem_K_iff _ hps.1 hps.2).1 hx
    rw [collarPushFun_of_mem (p := (x, u)) hps]
    simp only
    rw [flatten_of_apply_zero h1, h.left_inv hps.1, h1, zero_div, sub_zero, collarPoint,
      max_eq_right (by linarith), mul_zero, zero_smul, add_zero, h.left_inv hps.1, max_eq_left hσu]
  · have h1 : l x = 0 := by
      by_contra h1
      exact hps (hl (subset_tsupport l h1))
    rw [collarPushFun_of_notMem (p := (x, u)) hps, h1, hσ0]

-- The vertical move is continuous on the outer collar.
private theorem continuousOn_collarPushFun [T2Space X] (hKc : IsCompact K) (hlc : Continuous l)
    (hl : tsupport l ⊆ h.source ∩ h ⁻¹' flatCylinder q r) {σ : ℝ → ℝ → ℝ}
    (hσc : Continuous fun p : ℝ × ℝ => σ p.1 p.2) (hσ0 : ∀ v, σ 0 v = v)
    (hσ1 : ∀ a v, v ≤ -(1 / 2) → σ a v = v) (hσ : ∀ a, -1 < a → ∀ x, -1 < σ (l x) a) :
    ContinuousOn (collarPushFun h q r l σ) (outerCollar C K) := by
  have hr := H.pos
  intro p hp
  by_cases hps : p.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r
  · -- over the chart the map is given by a continuous formula
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun p' : X × ℝ => h p'.1) p :=
      ContinuousAt.comp (g := h) (f := Prod.fst) (h.continuousAt hps.1) continuousAt_fst
    have h2 : ContinuousAt (fun p' : X × ℝ => flatten (h p'.1)) p :=
      continuous_flatten.continuousAt.comp h1
    have h3 : flatten (h p.1) ∈ flatCylinder q r := flatten_mem hr hps.2
    have h4 : ContinuousAt (fun p' : X × ℝ => l (h.symm (flatten (h p'.1)))) p :=
      hlc.continuousAt.comp (ContinuousAt.comp (g := h.symm)
        (f := fun p' : X × ℝ => flatten (h p'.1)) (h.continuousAt_symm (H.subset_target h3)) h2)
    have h5 : ContinuousAt (fun p' : X × ℝ => p'.2 - h p'.1 0 / r) p :=
      continuousAt_snd.sub (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.continuousAt.comp
        h1).div_const r)
    have h6 : ContinuousAt (fun p' : X × ℝ => σ (l (h.symm (flatten (h p'.1))))
        (p'.2 - h p'.1 0 / r)) p :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => σ p.1 p.2)
        (f := fun p' : X × ℝ => (l (h.symm (flatten (h p'.1))), p'.2 - h p'.1 0 / r))
        hσc.continuousAt (h4.prodMk h5)
    have h7 : -1 < σ (l (h.symm (flatten (h p.1)))) (p.2 - h p.1 0 / r) :=
      hσ _ (H.collarPoint_eq hp hps).2 _
    have h8 : flatten (h p.1) + (r * max (-σ (l (h.symm (flatten (h p.1)))) (p.2 - h p.1 0 / r)) 0)
      •
        EuclideanSpace.single 0 1 ∈ h.target :=
      H.subset_target (H.add_smul_mem h3 (flatten_apply_zero _) h7)
    have h9 : ContinuousAt (fun p' : X × ℝ => collarPoint h r (flatten (h p'.1))
        (σ (l (h.symm (flatten (h p'.1)))) (p'.2 - h p'.1 0 / r))) p := by
      refine ContinuousAt.prodMk ?_ (h6.max continuousAt_const)
      refine ContinuousAt.comp (g := h.symm) (f := fun p' : X × ℝ => flatten (h p'.1) +
        (r * max (-σ (l (h.symm (flatten (h p'.1)))) (p'.2 - h p'.1 0 / r)) 0) •
          EuclideanSpace.single 0 1) (h.continuousAt_symm h8) ?_
      exact h2.add ((continuousAt_const.mul (h6.neg.max continuousAt_const)).smul
        continuousAt_const)
    refine h9.congr ?_
    filter_upwards [(isOpen_cylinder.preimage continuous_fst).mem_nhds hps] with p' hp'
    exact (collarPushFun_of_mem hp').symm
  · -- away from the chart the map is the identity
    set Z := K ∩ tsupport l
    have hZc : IsCompact Z := hKc.inter_right (isClosed_tsupport l)
    have hcyl : ∀ z ∈ Z, ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
        h z + (r * τ) • EuclideanSpace.single 0 1 ∈ flatCylinder q r := by
      intro z hz τ hτ
      have h1 := hl hz.2
      have h2 : h z 0 = 0 := (H.mem_K_iff z h1.1 h1.2).1 hz.1
      refine ⟨?_, ?_⟩
      · rw [flatten_add_smul]
        exact h1.2.1
      · rw [add_smul_single_apply_zero, h2, zero_add, abs_of_nonneg (mul_nonneg hr.le hτ.1)]
        have := hτ.2
        calc r * τ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left hτ.2 hr.le
          _ < r := by linarith
    set A : Set X := (fun p : X × ℝ => h.symm (h p.1 + (r * p.2) • EuclideanSpace.single 0 1)) ''
      (Z ×ˢ Icc (0 : ℝ) (1 / 2)) with hA
    have hAc : IsCompact A := by
      refine (hZc.prod isCompact_Icc).image_of_continuousOn ?_
      refine h.continuousOn_symm.comp ?_ fun p hp => H.subset_target (hcyl _ hp.1 _ hp.2)
      refine ContinuousOn.add ?_ (by fun_prop)
      exact h.continuousOn.comp continuousOn_fst fun p hp => (hl hp.1.2).1
    have hpA : p.1 ∉ A := by
      rintro ⟨⟨z, τ⟩, ⟨hz, hτ⟩, hzp⟩
      refine hps ?_
      have h1 := hcyl z hz τ hτ
      have h2 := H.subset_target h1
      rw [← hzp]
      refine ⟨h.map_target h2, ?_⟩
      rw [mem_preimage]
      simp only
      rwa [h.right_inv h2]
    have h1 : ∀ᶠ p' in 𝓝[outerCollar C K] p, collarPushFun h q r l σ p' = p' := by
      have h2 : ∀ᶠ p' : X × ℝ in 𝓝[outerCollar C K] p, p'.1 ∈ Aᶜ :=
        mem_nhdsWithin_of_mem_nhds
          ((hAc.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hpA)
      filter_upwards [h2, self_mem_nhdsWithin] with p' hp'A hp'
      by_cases hps' : p'.1 ∈ h.source ∩ h ⁻¹' flatCylinder q r
      · obtain ⟨h3, h4⟩ := H.collarPoint_eq hp' hps'
        have h5 := flatten_mem hr hps'.2
        have h6 := H.subset_target h5
        have h7 : h (h.symm (flatten (h p'.1))) = flatten (h p'.1) := h.right_inv h6
        rw [collarPushFun_of_mem hps']
        have h8 : σ (l (h.symm (flatten (h p'.1)))) (p'.2 - h p'.1 0 / r) =
            p'.2 - h p'.1 0 / r := by
          by_cases hl0 : l (h.symm (flatten (h p'.1))) = 0
          · rw [hl0, hσ0]
          · refine hσ1 _ _ ?_
            by_contra! hv
            refine hp'A ⟨(h.symm (flatten (h p'.1)), h p'.1 0 / r),
              ⟨⟨?_, subset_tsupport l hl0⟩, ?_⟩, ?_⟩
            · refine (H.mem_K_iff _ (h.map_target h6) (by rwa [h7])).2 ?_
              rw [h7, flatten_apply_zero]
            · rcases hp' with ⟨hC, h0⟩ | ⟨hK, h0⟩
              · rw [h0] at hv
                exact ⟨div_nonneg ((H.mem_C_iff _ hps'.1 hps'.2).1 hC) hr.le, by linarith⟩
              · simp only
                rw [(H.mem_K_iff _ hps'.1 hps'.2).1 hK, zero_div]
                constructor <;> norm_num
            · simp only
              rw [h7, mul_div_cancel₀ _ hr.ne', flatten_add_self, h.left_inv hps'.1]
        rw [h8, h3]
      · exact collarPushFun_of_notMem hps'
    refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_id h1 ?_
    exact collarPushFun_of_notMem hps

end IsCollarChart

end Push

section Shift

/-- The piecewise linear map of the line that is the identity up to `-1/2` and the translation by
`a` from `0` on. -/
private noncomputable def shiftUp (a v : ℝ) : ℝ := v + a * max 0 (min 1 (1 + 2 * v))

/-- The inverse of `shiftUp a` for `0 ≤ a`. -/
private noncomputable def shiftDown (a v : ℝ) : ℝ :=
    v - a * max 0 (min 1 ((1 + 2 * v) / (1 + 2 * |a|)))

private theorem continuous_shiftUp : Continuous fun p : ℝ × ℝ => shiftUp p.1 p.2 := by
  unfold shiftUp
  fun_prop

private theorem continuous_shiftDown : Continuous fun p : ℝ × ℝ => shiftDown p.1 p.2 := by
  unfold shiftDown
  have h : ∀ p : ℝ × ℝ, 1 + 2 * |p.1| ≠ 0 := fun p => by positivity
  fun_prop (disch := exact h _)

private theorem shiftUp_zero (v : ℝ) : shiftUp 0 v = v := by simp [shiftUp]

private theorem shiftDown_zero (v : ℝ) : shiftDown 0 v = v := by simp [shiftDown]

private theorem shiftUp_of_le (a : ℝ) {v : ℝ} (hv : v ≤ -(1 / 2)) : shiftUp a v = v := by
  rw [shiftUp, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero]

private theorem shiftDown_of_le (a : ℝ) {v : ℝ} (hv : v ≤ -(1 / 2)) : shiftDown a v = v := by
  rw [shiftDown, max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))), mul_zero, sub_zero]

private theorem shiftUp_of_nonneg (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : shiftUp a v = v + a := by
  rw [shiftUp, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

private theorem shiftDown_of_ge {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : a ≤ v) : shiftDown a v =
    v - a := by
  rw [shiftDown, abs_of_nonneg ha, min_eq_left ((one_le_div (by linarith)).2 (by linarith)),
    max_eq_right zero_le_one, mul_one]

private theorem shiftUp_of_mem (a : ℝ) {v : ℝ} (hv : -(1 / 2) ≤ v) (hv' : v ≤ 0) :
    shiftUp a v = v + a * (1 + 2 * v) := by
  rw [shiftUp, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem shiftDown_of_mem {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : -(1 / 2) ≤ v) (hv' : v ≤ a) :
    shiftDown a v = (v - a) / (1 + 2 * a) := by
  have h1 : (0 : ℝ) < 1 + 2 * a := by linarith
  rw [shiftDown, abs_of_nonneg ha, min_eq_right ((div_le_one h1).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) h1.le)]
  field_simp
  ring

private theorem lt_shiftUp {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : -1 < v) : -1 < shiftUp a v := by
  have h1 : 0 ≤ a * max 0 (min 1 (1 + 2 * v)) := mul_nonneg ha (le_max_left _ _)
  rw [shiftUp]
  linarith

private theorem lt_shiftDown {a : ℝ} (ha : 0 ≤ a) {v : ℝ} (hv : -1 < v) : -1 < shiftDown a v := by
  have h1 : (0 : ℝ) < 1 + 2 * a := by linarith
  rcases le_total v (-(1 / 2)) with h | h
  · rwa [shiftDown_of_le a h]
  · rcases le_total v a with h' | h'
    · rw [shiftDown_of_mem ha h h', lt_div_iff₀ h1]
      linarith
    · rw [shiftDown_of_ge ha h']
      linarith

private theorem shiftDown_shiftUp {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : shiftDown a (shiftUp a v) = v := by
  rcases le_total v (-(1 / 2)) with h | h
  · rw [shiftUp_of_le a h, shiftDown_of_le a h]
  · rcases le_total v 0 with h' | h'
    · have h2 : 0 ≤ a * (1 + 2 * v) := mul_nonneg ha (by linarith)
      have h3 : a * (1 + 2 * v) ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      rw [shiftUp_of_mem a h h', shiftDown_of_mem ha (by linarith) (by linarith)]
      field_simp
      ring
    · rw [shiftUp_of_nonneg a h', shiftDown_of_ge ha (by linarith)]
      ring

private theorem shiftUp_shiftDown {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : shiftUp a (shiftDown a v) = v := by
  have h1 : (0 : ℝ) < 1 + 2 * a := by linarith
  rcases le_total v (-(1 / 2)) with h | h
  · rw [shiftDown_of_le a h, shiftUp_of_le a h]
  · rcases le_total v a with h' | h'
    · rw [shiftDown_of_mem ha h h', shiftUp_of_mem a]
      · field_simp
        ring
      · rw [le_div_iff₀ h1]
        linarith
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    · rw [shiftDown_of_ge ha h', shiftUp_of_nonneg a (by linarith)]
      ring

end Shift

section Collar

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C K : Set X}

-- The vertical move over a chart, as a homeomorphism of the outer collar.
private theorem IsCollarChart.exists_homeomorph
    {h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
    {q : EuclideanSpace ℝ (Fin n)} {r : ℝ} (H : IsCollarChart C K h q r) (hKc : IsCompact K)
    {l : X → ℝ} (hlc : Continuous l) (hl0 : ∀ x, 0 ≤ l x)
    (hl : tsupport l ⊆ h.source ∩ h ⁻¹' flatCylinder q r) :
    ∃ g : outerCollar C K ≃ₜ outerCollar C K, ∀ (p : outerCollar C K) (x : X) (u : ℝ), x ∈ K →
      0 ≤ u → (p : X × ℝ) = (x, u) → (g p : X × ℝ) = (x, u + l x) := by
  have h1 : ∀ a, -1 < a → ∀ x, -1 < shiftUp (l x) a := fun a ha x => lt_shiftUp (hl0 x) ha
  have h2 : ∀ a, -1 < a → ∀ x, -1 < shiftDown (l x) a := fun a ha x => lt_shiftDown (hl0 x) ha
  have h3 := H.continuousOn_collarPushFun hKc hlc hl continuous_shiftUp shiftUp_zero
    (fun a v hv => shiftUp_of_le a hv) h1
  have h4 := H.continuousOn_collarPushFun hKc hlc hl continuous_shiftDown shiftDown_zero
    (fun a v hv => shiftDown_of_le a hv) h2
  refine ⟨⟨⟨fun p => ⟨_, H.collarPushFun_mem h1 p.2⟩, fun p => ⟨_, H.collarPushFun_mem h2 p.2⟩,
    fun p => ?_, fun p => ?_⟩, ?_, ?_⟩, ?_⟩
  · ext1
    simp only
    rw [H.collarPushFun_comp h1 p.2, H.collarPushFun_id (fun x a => shiftDown_shiftUp (hl0 x) a)
      p.2]
  · ext1
    simp only
    rw [H.collarPushFun_comp h2 p.2, H.collarPushFun_id (fun x a => shiftUp_shiftDown (hl0 x) a)
      p.2]
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 h3) _
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 h4) _
  · intro p x u hx hu hp
    change collarPushFun h q r l shiftUp (p : X × ℝ) = _
    have h5 := shiftUp_of_nonneg (l x) hu
    rw [hp, H.collarPushFun_of_mem_K shiftUp_zero hl hx (by rw [h5]; linarith [hl0 x]), h5]

-- Collaring theorem. Let `K` be a compact subset of a set `C` in a normal paracompact space such
-- that near every point of `K` the pair `(C, K)` is, in a chart, a half space with its boundary
-- hyperplane. Then there is a continuous injection of `K × [0, 1]` into `C` that extends the
-- inclusion of `K × {0}` and maps the rest of `K × [0, 1]` off `K`.
theorem exists_collar [NormalSpace X] [ParacompactSpace X] (hKc : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ (h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
      (q : EuclideanSpace ℝ (Fin n)) (r : ℝ), IsCollarChart C K h q r ∧
        x ∈ h.source ∩ h ⁻¹' flatCylinder q r) :
    ∃ c : X × ℝ → X, ContinuousOn c (K ×ˢ Icc 0 1) ∧ InjOn c (K ×ˢ Icc 0 1) ∧
      (∀ x ∈ K, c (x, 0) = x) ∧ (∀ p ∈ K ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → c p ∈ C \ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Prod.fst, by simp, by simp, by simp, by simp⟩
  have : Nonempty (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) := ⟨(hloc x₀ hx₀).choose⟩
  choose! h q r H hx using hloc
  -- finitely many charts and a partition of unity
  obtain ⟨t, htK, ht⟩ := hKc.elim_nhds_subcover (fun x => (h x).source ∩ h x ⁻¹' flatCylinder (q x)
    (r x))
    fun x hxK => IsCollarChart.isOpen_cylinder.mem_nhds (hx x hxK)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate hKc.isClosed
    (fun i : t => (h i).source ∩ h i ⁻¹' flatCylinder (q i) (r i))
    (fun i => IsCollarChart.isOpen_cylinder) (by
      refine ht.trans fun x hx => ?_
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨⟨i, hi⟩, hxi⟩)
  -- the composition of the vertical moves
  have key : ∀ s : Finset t, ∃ G : outerCollar C K ≃ₜ outerCollar C K,
      ∀ (p : outerCollar C K) (x : X) (u : ℝ), x ∈ K → 0 ≤ u → (p : X × ℝ) = (x, u) →
        (G p : X × ℝ) = (x, u + ∑ i ∈ s, f i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, fun p x u _ _ hp => by simpa using hp⟩
    | insert i s his ih =>
      obtain ⟨G, hG⟩ := ih
      obtain ⟨g, hg⟩ := (H i (htK i i.2)).exists_homeomorph hKc (f i).continuous (f.nonneg i) (hf i)
      refine ⟨G.trans g, fun p x u hxK hu hp => ?_⟩
      have h1 := hG p x u hxK hu hp
      have h2 : 0 ≤ ∑ i ∈ s, f i x := Finset.sum_nonneg fun i _ => f.nonneg i x
      rw [Homeomorph.trans_apply, hg _ x _ hxK (by linarith) h1, Finset.sum_insert his]
      congr 1
      ring
  obtain ⟨G, hG⟩ := key Finset.univ
  have hG' : ∀ (p : outerCollar C K) (x : X) (u : ℝ), x ∈ K → 0 ≤ u → (p : X × ℝ) = (x, u) →
      (G p : X × ℝ) = (x, u + 1) := by
    intro p x u hxK hu hp
    have h1 := f.sum_eq_one hxK
    rw [finsum_eq_sum_of_fintype] at h1
    rw [hG p x u hxK hu hp, h1]
  -- points of the outer collar of height at most one come from `C`
  have hmem : ∀ p : X × ℝ, p ∈ K ×ˢ Icc (0 : ℝ) 1 → ((p.1, 1 - p.2) : X × ℝ) ∈ outerCollar C K :=
    fun p hp => Or.inr ⟨hp.1, by simpa using hp.2.2⟩
  have hsnd : ∀ (p : X × ℝ) (hp : p ∈ K ×ˢ Icc (0 : ℝ) 1),
      ((G.symm ⟨_, hmem p hp⟩ : outerCollar C K) : X × ℝ).2 = 0 := by
    intro p hp
    rcases (G.symm ⟨_, hmem p hp⟩).2 with h1 | ⟨h1, h2⟩
    · exact h1.2
    · have h3 := hG' (G.symm ⟨_, hmem p hp⟩) _ _ h1 h2 rfl
      rw [Homeomorph.apply_symm_apply] at h3
      have h4 : (1 : ℝ) - p.2 = _ + 1 := congrArg Prod.snd h3
      have h5 := hp.2.1
      linarith
  let c : X × ℝ → X := fun p => if hp : p ∈ K ×ˢ Icc (0 : ℝ) 1 then
    ((G.symm ⟨_, hmem p hp⟩ : outerCollar C K) : X × ℝ).1 else p.1
  have hc : ∀ (p : X × ℝ) (hp : p ∈ K ×ˢ Icc (0 : ℝ) 1),
      c p = ((G.symm ⟨_, hmem p hp⟩ : outerCollar C K) : X × ℝ).1 := fun p hp => dite_eq_left hp
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun p : ↥(K ×ˢ Icc (0 : ℝ) 1) =>
        ((G.symm ⟨_, hmem p p.2⟩ : outerCollar C K) : X × ℝ).1 := by
      refine continuous_fst.comp (continuous_subtype_val.comp (G.symm.continuous.comp ?_))
      refine Continuous.subtype_mk ?_ _
      fun_prop
    exact h1.congr fun p => (hc p p.2).symm
  · intro p hp p' hp' hpp'
    rw [hc p hp, hc p' hp'] at hpp'
    have h1 : G.symm ⟨_, hmem p hp⟩ = G.symm ⟨_, hmem p' hp'⟩ := by
      ext1
      exact Prod.ext hpp' ((hsnd p hp).trans (hsnd p' hp').symm)
    have h2 := congrArg Subtype.val (G.symm.injective h1)
    simp only [Prod.mk.injEq, sub_right_inj] at h2
    exact Prod.ext h2.1 h2.2
  · intro x hxK
    have hp : ((x, 0) : X × ℝ) ∈ K ×ˢ Icc (0 : ℝ) 1 := ⟨hxK, by simp⟩
    rw [hc _ hp]
    have h1 : ((x, 0) : X × ℝ) ∈ outerCollar C K := Or.inr ⟨hxK, le_rfl⟩
    have h2 : G ⟨_, h1⟩ = ⟨_, hmem _ hp⟩ := by
      ext1
      rw [hG' ⟨_, h1⟩ x 0 hxK le_rfl rfl]
      simp
    rw [← h2, Homeomorph.symm_apply_apply]
  · intro p hp hp0
    rw [hc p hp]
    have hnot : ((G.symm ⟨_, hmem p hp⟩ : outerCollar C K) : X × ℝ).1 ∉ K := by
      intro h1
      have h3 := hG' (G.symm ⟨_, hmem p hp⟩) _ 0 h1 le_rfl (Prod.ext rfl (hsnd p hp))
      rw [Homeomorph.apply_symm_apply] at h3
      have h4 : (1 : ℝ) - p.2 = 0 + 1 := congrArg Prod.snd h3
      linarith
    refine ⟨?_, hnot⟩
    rcases (G.symm ⟨_, hmem p hp⟩).2 with h1 | h1
    · exact h1.1
    · exact absurd h1.1 hnot

end Collar

end MathlibExt.Topology.Annulus.Internal
