/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.EMetricSpace.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Knaster-Kuratowski-Mazurkiewicz lemma

Proved via Sperner's lemma on iterated barycentric subdivisions plus a
mesh-shrinking limit argument: fully labeled simplices at every level, a
convergent subsequence in the compact simplex (mesh `(n/(n+1))^k → 0`), and
closedness of the cover.

* **Chains.** A cell is the list of its vertices, and a chain is a formal sum of cells modulo 2.
  The barycentric subdivision `sd` is the cone from the barycenter over the subdivided boundary,
  and it commutes with the boundary `bd` (`bd_sd`).
* **Mesh.** If the `m` vertices of a cell are at distance at most `δ` from each other, then those
  of the cells of its `k`-fold subdivision are at distance at most `(1 - 1 / m) ^ k * δ` from each
  other (`sd_pow_mem`).
* **Sperner's lemma** (`parity_sd`, `sperner`). Let every point of a face of the standard simplex
  be labelled by a vertex of that face, and let the vertices `i :: s` be distinct. A cell in the
  face `i :: s` has the labels `i :: s` if and only if an odd number of its facets has the labels
  `s`. By induction on the face, an iterated subdivision of a face has an odd number of cells that
  carry all its labels.

Primary source: B. Knaster, C. Kuratowski, S. Mazurkiewicz,
"Ein Beweis des Fixpunktsatzes für n-dimensionale Simplexe",
Fundamenta Mathematicae 14 (1929), 132–137, DOI 10.4064/fm-14-1-132-137.
-/

namespace MathlibExt.Analysis.Convex.KKM

section Chains

variable {E M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]

/-- Chains modulo 2: formal sums of cells, a cell being the list of its vertices. -/
private abbrev Chain (E : Type*) := List E →₀ ZMod 2

/-- The chain of a single cell. -/
private noncomputable abbrev cell (σ : List E) : Chain E := Finsupp.single σ 1

/-- The linear map on chains that takes the value `f σ` on every cell `σ`. -/
private noncomputable def lift (f : List E → M) : Chain E →ₗ[ZMod 2] M :=
  Finsupp.linearCombination _ f

@[simp]
private lemma lift_cell (f : List E → M) (σ : List E) : lift f (cell σ) = f σ := by simp [lift]

/-- Linear maps on chains that agree on every cell are equal. -/
private lemma chain_ext {f g : Chain E →ₗ[ZMod 2] M} (h : ∀ σ, f (cell σ) = g (cell σ)) : f = g :=
  Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (h σ)

/-- The chains all of whose cells lie in `A`. -/
private noncomputable abbrev cells (A : Set (List E)) : Submodule (ZMod 2) (Chain E) :=
  Finsupp.supported _ _ A

private lemma cell_mem {A : Set (List E)} {σ : List E} (h : σ ∈ A) : cell σ ∈ cells A :=
  Finsupp.single_mem_supported _ 1 h

/-- A linear map that sends the cells in `A` into a submodule `H` sends the chains of such cells
into `H`. -/
private lemma map_mem {A : Set (List E)} {H : Submodule (ZMod 2) M} {T : Chain E →ₗ[ZMod 2] M}
    (h : ∀ σ ∈ A, T (cell σ) ∈ H) {c : Chain E} (hc : c ∈ cells A) : T c ∈ H := by
  rw [cells, Finsupp.supported_eq_span_single] at hc
  exact Submodule.span_le (p := H.comap T).2 (Set.forall_mem_image.2 h) hc

/-- Linear maps that agree on the cells in `A` agree on the chains of such cells. -/
private lemma eq_of_mem {A : Set (List E)} {f g : Chain E →ₗ[ZMod 2] M}
    (h : ∀ σ ∈ A, f (cell σ) = g (cell σ)) {c : Chain E} (hc : c ∈ cells A) : f c = g c := by
  rw [cells, Finsupp.supported_eq_span_single] at hc
  exact LinearMap.eqOn_span (Set.forall_mem_image.2 h) hc

/-- The cone with apex `a`, which adds the vertex `a` in front of every cell. -/
private noncomputable def cone (a : E) : Chain E →ₗ[ZMod 2] Chain E := lift fun σ => cell (a :: σ)

/-- The boundary of a cell, the sum of its facets. The boundary of a point is the empty cell, and
that of the empty cell is `0`. -/
private noncomputable def bdCell : List E → Chain E
  | [] => 0
  | a :: σ => cell σ + cone a (bdCell σ)

/-- The boundary of a chain. -/
private noncomputable def bd : Module.End (ZMod 2) (Chain E) := lift bdCell

/-- The boundary of a cone is the sum of its base and the cone over the boundary of the base. -/
private lemma bd_cone (a : E) (c : Chain E) : bd (cone a c) = c + cone a (bd c) :=
  LinearMap.congr_fun (chain_ext (f := bd ∘ₗ cone a) (g := .id + cone a ∘ₗ bd)
    fun σ => by simp [bd, cone, bdCell]) c

/-- The boundary of the boundary of a cell is `0`. -/
private lemma bd_bdCell : ∀ σ : List E, bd (bdCell σ) = 0
  | [] => map_zero _
  | a :: σ => by
    rw [bdCell, map_add, bd_cone, bd_bdCell σ, bd, lift_cell, map_zero, add_zero,
      ZModModule.add_self]

/-- Every facet of a cell is a sublist with one vertex less. -/
private lemma bdCell_mem : ∀ σ : List E,
    bdCell σ ∈ cells {τ | τ.Sublist σ ∧ τ.length + 1 = σ.length}
  | [] => zero_mem _
  | a :: σ => add_mem (cell_mem ⟨List.sublist_cons_self a σ, rfl⟩) <| map_mem (fun τ hτ => by
      rw [cone, lift_cell]
      exact cell_mem ⟨hτ.1.cons_cons a, by simpa using hτ.2⟩) (bdCell_mem σ)

end Chains

section Subdivision

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The cells with `m` vertices, all in `K` and at distance at most `δ` from each other. -/
private def small (K : Set E) (m : ℕ) (δ : ℝ) : Set (List E) :=
  {σ | σ.length = m ∧ (∀ x ∈ σ, x ∈ K) ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ δ}

/-- Let `b ∈ K` and `0 ≤ δ`. The cone with apex `b` over cells with `m` vertices in `K`, at distance
at most `δ` from `b` and from each other, consists of cells with `m + 1` vertices in `K`, at
distance at most `δ` from each other. -/
private lemma cone_mem {K : Set E} {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {b : E} (hb : b ∈ K)
    {c : Chain E} (hc : c ∈ cells (small (K ∩ Metric.closedBall b δ) m δ)) :
    cone b c ∈ cells (small K (m + 1) δ) := by
  refine map_mem (fun τ hτ => ?_) hc
  obtain ⟨hl, hK, hτ⟩ := hτ
  rw [cone, lift_cell]
  refine cell_mem ⟨by simp [hl], List.forall_mem_cons.2 ⟨hb, fun x hx => (hK x hx).1⟩, ?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨⟨by simpa, fun x hx => (dist_comm _ _).trans_le (hK x hx).2⟩,
    fun x hx => ⟨(hK x hx).2, hτ x hx⟩⟩

variable [NormedSpace ℝ E]

/-- The barycenter of the vertices of a nonempty cell, and `0` for the empty cell. -/
private noncomputable def bary (σ : List E) : E := ∑ i : Fin σ.length, (σ.length : ℝ)⁻¹ • σ[i]

/-- The barycenter of a nonempty cell lies in every convex set that contains its vertices. -/
private lemma bary_mem {σ : List E} (hσ : σ ≠ []) {K : Set E} (hK : Convex ℝ K)
    (h : ∀ x ∈ σ, x ∈ K) : bary σ ∈ K :=
  hK.sum_mem (fun _ _ => by positivity) (by simp [hσ]) fun _ _ => h _ (List.getElem_mem _)

/-- If a cell has at most `N` vertices, at distance at most `δ` from each other, then its
barycenter is at distance at most `(1 - 1 / N) * δ` from each vertex. -/
private lemma dist_bary_le {σ : List E} {N : ℕ} (hN : σ.length ≤ N) {δ : ℝ}
    (hδ : ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ δ) {y : E} (hy : y ∈ σ) :
    dist y (bary σ) ≤ (1 - (N : ℝ)⁻¹) * δ := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hl : (0 : ℝ) < σ.length := by exact_mod_cast j.zero_le.trans_lt hj
  have h0 : 0 ≤ δ := dist_nonneg.trans (hδ _ hy _ hy)
  have h1 : dist (bary σ) σ[j] ≤ ∑ i : Fin σ.length, (σ.length : ℝ)⁻¹ • dist σ[i] σ[j] :=
    (convexOn_dist _ convex_univ).map_sum_le (fun _ _ => by positivity) (by simp [hl.ne'])
      fun _ _ => trivial
  -- the distance from `σ[j]` to itself is `0`
  have h2 : (σ.length : ℝ)⁻¹ * δ ≤ ∑ i : Fin σ.length, (σ.length : ℝ)⁻¹ * (δ - dist σ[i] σ[j]) := by
    simpa using Finset.single_le_sum (f := fun i : Fin σ.length =>
      (σ.length : ℝ)⁻¹ * (δ - dist σ[i] σ[j])) (fun i _ => mul_nonneg (by positivity)
        (sub_nonneg.2 (hδ _ (List.getElem_mem _) _ hy))) (Finset.mem_univ ⟨j, hj⟩)
  have h3 : ∑ i : Fin σ.length, (σ.length : ℝ)⁻¹ * (δ - dist σ[i] σ[j]) =
      δ - ∑ i : Fin σ.length, (σ.length : ℝ)⁻¹ • dist σ[i] σ[j] := by simp [mul_sub, hl.ne']
  calc dist σ[j] (bary σ) ≤ (1 - (σ.length : ℝ)⁻¹) * δ := by rw [dist_comm]; linarith
    _ ≤ _ := by gcongr

/-- The barycentric subdivision of cells with `m` vertices: the cone from the barycenter over the
subdivided boundary. -/
private noncomputable def sd : ℕ → Module.End (ZMod 2) (Chain E)
  | 0 => 1
  | m + 1 => lift fun σ => cone (bary σ) (sd m (bdCell σ))

/-- The boundary of the subdivision is the subdivision of the boundary. -/
private lemma bd_sd (m : ℕ) : SemiconjBy (bd (E := E)) (sd (m + 1)) (sd m) := by
  refine chain_ext fun σ => ?_
  have h : bd (sd m (bdCell σ)) = 0 := by
    cases m with
    | zero => exact bd_bdCell σ
    | succ m => rw [← mul_apply_eq_comp, bd_sd m, mul_apply_eq_comp, bd_bdCell, map_zero]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sd, lift_cell, bd_cone, h, map_zero, add_zero, bd,
    lift_cell]

/-- Let `K` be convex and `m ≤ N`. Subdividing a cell with `m` vertices in `K`, at distance at most
`δ` from each other, gives cells with `m` vertices in `K`, at distance at most `(1 - 1 / N) * δ`
from each other. -/
private lemma sd_mem {N : ℕ} {δ : ℝ} : ∀ {m : ℕ} {σ : List E} {K : Set E}, m ≤ N → Convex ℝ K →
    σ ∈ small K m δ → sd m (cell σ) ∈ cells (small K m ((1 - (N : ℝ)⁻¹) * δ))
  | 0, σ, K, _, _, hσ => by
    obtain rfl := List.length_eq_zero_iff.1 hσ.1
    exact cell_mem (by simp [small])
  | m + 1, σ, K, hN, hK, ⟨hl, hσK, hδ⟩ => by
    have h0 := List.ne_nil_of_length_eq_add_one hl
    have hb x (hx : x ∈ σ) := dist_bary_le (hl.trans_le hN) hδ hx
    rw [sd, lift_cell]
    refine cone_mem (dist_nonneg.trans (hb _ (σ.head_mem h0))) (bary_mem h0 hK hσK)
      (map_mem (fun τ hτ => ?_) (bdCell_mem σ))
    have hs := hτ.1.subset
    exact sd_mem (by omega) (hK.inter (convex_closedBall _ _)) ⟨by have := hτ.2; omega,
      fun x hx => ⟨hσK x (hs hx), hb x (hs hx)⟩, fun x hx y hy => hδ x (hs hx) y (hs hy)⟩

/-- Let `K` be convex. Subdividing `k` times a cell with `m` vertices in `K`, at distance at most
`δ` from each other, gives cells with `m` vertices in `K`, at distance at most
`(1 - 1 / m) ^ k * δ` from each other. -/
private lemma sd_pow_mem {m : ℕ} {σ : List E} {K : Set E} {δ : ℝ} (hK : Convex ℝ K)
    (hσ : σ ∈ small K m δ) (k : ℕ) :
    (sd m ^ k) (cell σ) ∈ cells (small K m ((1 - (m : ℝ)⁻¹) ^ k * δ)) := by
  induction k with
  | zero => exact cell_mem (by simpa using hσ)
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    exact map_mem (fun τ hτ => sd_mem le_rfl hK hτ) ih

end Subdivision

section Sperner

variable {I : Type*} [Fintype I]

/-- For a finite set `I`, the face of the standard simplex in `I → ℝ` spanned by the vertices
in `s`. -/
private def face (s : List I) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}

/-- The faces of the standard simplex are convex. -/
private lemma convex_face (s : List I) : Convex ℝ (face s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_,
    fun i hi => by simp [hx.2.2 i hi, hy.2.2 i hi]⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1, hab]

variable [DecidableEq I]

/-- The vertices in `s` of the standard simplex, as a cell. -/
private def vert (s : List I) : List (I → ℝ) := s.map fun i => Pi.single i 1

/-- The vertices in `s` lie in the face `s`, at distance at most `1` from each other. -/
private lemma vert_mem (s : List I) : vert s ∈ small (face s) s.length 1 := by
  refine ⟨by simp [vert], ?_, ?_⟩ <;> simp only [vert, List.forall_mem_map]
  · refine fun i hi => ⟨fun j => ?_, by simp, fun j hj => Pi.single_eq_of_ne ?_ _⟩
    · simp only [Pi.single_apply]; split_ifs <;> simp
    · rintro rfl; exact hj hi
  · refine fun i _ j _ => (dist_pi_le_iff zero_le_one).2 fun l => ?_
    simp only [Pi.single_apply]; split_ifs <;> simp

variable {E : Type*}

/-- The number modulo 2 of the cells of a chain whose vertices have the labels `s`. -/
private noncomputable def parity (ℓ : E → I) (s : Multiset I) : Chain E →ₗ[ZMod 2] ZMod 2 :=
  lift fun σ => if (σ.map ℓ : Multiset I) = s then 1 else 0

/-- Let there be finitely many labels. Modulo 2, a cell with labels `x ::ₘ s` has `s.count x + 1`
facets with labels `s`, and a cell whose labels are not of this form has none. -/
private lemma parity_bdCell (ℓ : E → I) (σ : List E) (s : Multiset I) :
    parity ℓ s (bdCell σ) = ∑ x : I, ((s.count x : ZMod 2) + 1) * parity ℓ (x ::ₘ s) (cell σ) := by
  induction σ generalizing s with
  | nil => simp [bdCell, parity]
  | cons a σ ih =>
    rw [bdCell, map_add]
    by_cases h : ℓ a ∈ s
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
      have h1 : parity ℓ (ℓ a ::ₘ t) (cone a (bdCell σ)) = parity ℓ t (bdCell σ) :=
        LinearMap.congr_fun (chain_ext (f := parity ℓ _ ∘ₗ cone a) fun τ => by
          simp [parity, cone, ← Multiset.cons_coe]) _
      have h2 x : parity ℓ (x ::ₘ ℓ a ::ₘ t) (cell (a :: σ)) = parity ℓ (x ::ₘ t) (cell σ) := by
        simp [parity, ← Multiset.cons_coe, Multiset.cons_swap x]
      simp only [h1, ih, h2, Multiset.count_cons]
      simp [add_mul, Finset.sum_add_distrib]
      ring
    · have h1 : parity ℓ s (cone a (bdCell σ)) = 0 :=
        LinearMap.congr_fun (chain_ext (f := parity ℓ s ∘ₗ cone a) (g := 0) fun τ => by
          have h1 : ℓ a ::ₘ (τ.map ℓ : Multiset I) ≠ s := fun h1 => h (h1 ▸ by simp)
          simp [parity, cone, h1, ← Multiset.cons_coe]) _
      rw [h1, add_zero, Finset.sum_eq_single (ℓ a) (fun x _ hx => ?_) (by simp)]
      · simp [parity, h, ← Multiset.cons_coe]
      · have h2 : ℓ a ::ₘ (σ.map ℓ : Multiset I) ≠ x ::ₘ s := fun h2 =>
          h ((Multiset.mem_cons.1 (h2 ▸ Multiset.mem_cons_self _ _)).resolve_left hx.symm)
        simp [parity, h2, ← Multiset.cons_coe]

/-- Let every point of a face of the standard simplex be labelled by a vertex of that face. Then
the `k`-fold barycentric subdivision of the face with the distinct vertices `s` has an odd number
of cells with labels `s`. -/
private lemma parity_sd {ℓ : (I → ℝ) → I} (hℓ : ∀ s, ∀ x ∈ face s, ℓ x ∈ s) (k : ℕ) :
    ∀ s : List I, s.Nodup → parity ℓ s ((sd s.length ^ k) (cell (vert s))) = 1
  | [], _ => by simp [sd, parity, vert]
  | i :: s, hs => by
    obtain ⟨his, hs'⟩ := List.nodup_cons.1 hs
    -- a cell in the face `i :: s` has labels `i :: s` iff it has an odd number of facets with
    -- labels `s`
    have h1 : parity ℓ (i :: s) ((sd (s.length + 1) ^ k) (cell (vert (i :: s)))) =
        parity ℓ s (bd ((sd (s.length + 1) ^ k) (cell (vert (i :: s))))) := by
      refine eq_of_mem (g := parity ℓ s ∘ₗ bd) (fun τ hτ => ?_)
        (sd_pow_mem (convex_face (i :: s)) (vert_mem (i :: s)) k)
      rw [LinearMap.comp_apply, bd, lift_cell, parity_bdCell, Finset.sum_eq_single i]
      · simp [his]
      · intro x _ hx
        rw [parity, lift_cell, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
        intro h
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 (h ▸ Multiset.mem_cons_self x _))
        rw [Multiset.coe_count, List.count_eq_one_of_mem hs'
          ((List.mem_cons.1 (hℓ _ y (hτ.2.1 y hy))).resolve_left hx)]
        rfl
      · simp
    -- the facets of the face `i :: s` other than `s` have no cell with labels `s`
    have h2 : parity ℓ s ((sd s.length ^ k) (cone (Pi.single i 1) (bdCell (vert s)))) = 0 := by
      refine eq_of_mem (f := parity ℓ s ∘ₗ (sd s.length ^ k) ∘ₗ cone _) (g := 0) (fun τ hτ => ?_)
        (bdCell_mem (vert s))
      obtain ⟨t, -, rfl⟩ := List.sublist_map_iff.1 hτ.1
      have ht : (i :: t).length = s.length := by simpa [vert] using hτ.2
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone, lift_cell, ← ht]
      refine eq_of_mem (g := 0) (fun ρ hρ => ?_)
        (sd_pow_mem (convex_face (i :: t)) (vert_mem (i :: t)) k)
      rw [parity, lift_cell, ite_eq_right fun h => ?_, LinearMap.zero_apply]
      have hst : s ⊆ t := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((Multiset.coe_eq_coe.1 h).mem_iff.2 hx)
        exact (List.mem_cons.1 (hℓ _ y (hρ.2.1 y hy))).resolve_left fun h => his (h ▸ hx)
      exact absurd (hs'.subperm hst).length_le (by simp [← ht])
    rw [List.length_cons, h1, ← mul_apply_eq_comp, (bd_sd _).pow_right k, mul_apply_eq_comp, bd,
      lift_cell, vert, List.map_cons, bdCell, map_add, map_add, ← vert, parity_sd hℓ k s hs', h2,
      add_zero]

/-- **Sperner's lemma** for iterated barycentric subdivisions. Let every point of a face of the
standard simplex be labelled by a vertex of that face. Then some cell of the `k`-fold barycentric
subdivision of the face with the distinct vertices `s` carries all the labels in `s`. -/
private lemma sperner {ℓ : (I → ℝ) → I} (hℓ : ∀ s, ∀ x ∈ face s, ℓ x ∈ s) (k : ℕ) {s : List I}
    (hs : s.Nodup) :
    ∃ τ ∈ ((sd s.length ^ k) (cell (vert s))).support, ∀ i ∈ s, ∃ x ∈ τ, ℓ x = i := by
  by_contra! h
  refine zero_ne_one ((eq_of_mem (g := 0) (fun τ hτ => ?_)
    (Finsupp.mem_supported_support _ _)).symm.trans (parity_sd hℓ k s hs))
  obtain ⟨i, hi, h⟩ := h τ hτ
  rw [parity, lift_cell, ite_eq_right fun h1 => ?_, LinearMap.zero_apply]
  obtain ⟨x, hx, hxi⟩ := List.mem_map.1 ((Multiset.coe_eq_coe.1 h1).mem_iff.2 hi)
  exact h x hx hxi

end Sperner

@[expose] public section

variable {n : ℕ}

open Classical Topology Filter in
/-- **Knaster–Kuratowski–Mazurkiewicz lemma.** Let `F₀, …, Fₙ` be closed subsets of the
standard simplex `Δⁿ = Convexity.StdSimplex ℝ (Fin (n + 1))` such that every point `x` lies in
some `Fᵢ` with `xᵢ > 0`. Then the sets `Fᵢ` have a common point.

The covering hypothesis is the KKM condition in pointwise form: a point `x` lies in the face
spanned by the vertices of its support, so "every face `conv {eᵢ : i ∈ I}` is covered by
`⋃_{i ∈ I} Fᵢ`" is equivalent to it. The proof applies Sperner's lemma to the labelling
`x ↦ i` on the vertices of the `k`-th iterated barycentric subdivision, obtains a fully labelled
cell at every level, and passes to the limit using compactness, the mesh bound `(n/(n+1))ᵏ` and
closedness of the `Fᵢ`.

Source: B. Knaster, C. Kuratowski, S. Mazurkiewicz, "Ein Beweis des Fixpunktsatzes für
n-dimensionale Simplexe", Fundamenta Mathematicae 14 (1929), 132–137. -/
theorem kkm_lemma
    (F : Fin (n + 1) → Set (Convexity.StdSimplex ℝ (Fin (n + 1))))
    (hF_closed : ∀ i, IsClosed (F i))
    (hF_cover : ∀ x : Convexity.StdSimplex ℝ (Fin (n + 1)),
      ∃ i : Fin (n + 1), 0 < x.weights i ∧ x ∈ F i) :
    ∃ x : Convexity.StdSimplex ℝ (Fin (n + 1)), ∀ i, x ∈ F i := by
  let w (p : Convexity.StdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ := p.weights
  have hw : IsClosedEmbedding w := Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ _
  have hface s : face s ⊆ Set.range w := fun x hx => by
    simpa [w, Convexity.StdSimplex.range_toFun_comp_weights] using And.intro hx.1 hx.2.1
  -- label every point `x` of the simplex by some `i` with `x i > 0` and `x ∈ F i`
  have hcover : ∀ x ∈ Set.range w, ∃ i, 0 < x i ∧ x ∈ w '' F i := by
    rintro _ ⟨p, rfl⟩
    exact (hF_cover p).imp fun i hi => ⟨hi.1, p, hi.2, rfl⟩
  choose! ℓ hℓ using hcover
  -- the vertices of a fully labelled cell of the `k`-fold subdivision
  have hcell (k : ℕ) : ∃ p : Fin (n + 1) → Convexity.StdSimplex ℝ (Fin (n + 1)),
      (∀ i, p i ∈ F i) ∧ ∀ i j, dist (w (p i)) (w (p j)) ≤ (n / (n + 1) : ℝ) ^ k := by
    obtain ⟨τ, hτ, h⟩ := sperner (ℓ := ℓ) (fun s x hx => by_contra fun h =>
      (hℓ x (hface s hx)).1.ne' (hx.2.2 _ h)) k (List.nodup_finRange (n + 1))
    have hτ' := (Finsupp.mem_supported _ _).1 (sd_pow_mem (convex_face _) (vert_mem _) k) hτ
    choose x hx hxℓ using fun i => h i (List.mem_finRange i)
    have hxF i : x i ∈ w '' F i := by
      simpa only [hxℓ] using (hℓ (x i) (hface _ (hτ'.2.1 _ (hx i)))).2
    choose p hp hpx using hxF
    refine ⟨p, hp, fun i j => ?_⟩
    have hn : (1 - ((n + 1 : ℕ) : ℝ)⁻¹) = n / (n + 1) := by push_cast; field_simp; ring
    simpa only [hpx, List.length_finRange, hn, mul_one] using hτ'.2.2 _ (hx i) _ (hx j)
  choose p hpF hp using hcell
  -- pass to the limit along a subsequence
  have := hw.isEmbedding.firstCountableTopology
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq (fun k => p k 0)
  have hpow : Tendsto (fun k => (n / (n + 1) : ℝ) ^ φ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (lt_add_one _))).comp hφ.tendsto_atTop
  have ha' i : Tendsto (fun k => p (φ k) i) atTop (𝓝 a) :=
    hw.isInducing.tendsto_nhds_iff.2 ((hw.isInducing.tendsto_nhds_iff.1 ha).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun k => hp (φ k) 0 i) hpow))
  exact ⟨a, fun i => (hF_closed i).mem_of_tendsto (ha' i) (.of_forall fun k => hpF (φ k) i)⟩

end

end MathlibExt.Analysis.Convex.KKM
