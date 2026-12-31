/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP

Only endpoints need records. Given a well-formed graph and an embedding, rank the occupied
levels separately along each axis. This preserves distinct sites and unit steps, and bounds
the coordinates in the resulting records by twice the edge count. In the other direction,
isolated vertices can use fresh negative sites.

A record has a vertex label and three natural-number coordinates. The verifier checks that
the edge list is well formed, labels coincide exactly when sites coincide, and every edge
has witnesses at adjacent sites. It never enumerates the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance)
open PartialGridRecognition (WellFormed)
open MetaMathlibExt BitstringEncoding StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Record := ℕ × ℕ × ℕ × ℕ

private def point (r : Record) : Site 3 := fun j => (![r.2.1, r.2.2.1, r.2.2.2] j : ℕ)

private def Placement (es : List (ℕ × ℕ)) (rs : List Record) : Prop :=
  (∀ r ∈ rs, ∀ s ∈ rs, r.1 = s.1 ↔ point r = point s) ∧
    ∀ e ∈ es, ∃ r ∈ rs, e.1 = r.1 ∧ ∃ s ∈ rs, e.2 = s.1 ∧
      (hypercubicLattice 3).Adj (point r) (point s)

private def check (q : UnitLengthTreeGridEmbeddingInstance × List Record) : Bool :=
  letI : Decidable (WellFormed q.1 ∧ Placement q.1.2 q.2) := by
    unfold WellFormed Placement hypercubicLattice NearestNeighbour
    infer_instance
  decide (WellFormed q.1 ∧ Placement q.1.2 q.2)

private theorem polyCheck : PolyRaw check := by
  have dist (a b : ℕ) : ((a : ℤ) - b).natAbs = a - b + (b - a) := by omega
  have he (r s : Record) : point r = point s ↔ r.2 = s.2 := by
    simp [point, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  unfold check
  simp only [WellFormed, Placement, ← List.dedup_eq_self, ne_eq, he, hypercubicLattice_adj,
    Fin.sum_univ_three, point, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, dist, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, decide_not, Bool.decide_iff_dist, beq_eq_decide]
  fun_prop

private theorem placement_sound {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Record}
    (h : Placement es rs) : PartialThreeDimensionalGridFeasible (n, es) := by
  classical
  let absent (v : Fin n) : Site 3 := fun _ => -(v.val : ℤ) - 1
  have hex (v : Fin n) : ∃ p : Site 3, (∀ r ∈ rs, v.val = r.1 → p = point r) ∧
      (p = absent v ∨ ∃ r ∈ rs, v.val = r.1 ∧ p = point r) := by
    by_cases hv : ∃ r ∈ rs, v.val = r.1
    · obtain ⟨r, hr, hv⟩ := hv
      exact ⟨point r, fun s hs hs' => (h.1 r hr s hs).mp (hv.symm.trans hs'),
        Or.inr ⟨r, hr, hv, rfl⟩⟩
    · exact ⟨absent v, fun r hr he => (hv ⟨r, hr, he⟩).elim, Or.inl rfl⟩
  choose f hf using hex
  have hmap (u v : Fin n) (he : (u.val, v.val) ∈ es) :
      (hypercubicLattice 3).Adj (f u) (f v) := by
    obtain ⟨r, hr, hu, s, hs, hv, hadj⟩ := h.2 _ he
    rwa [(hf u).1 r hr hu, (hf v).1 s hs hv]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v huv
    rcases huv.2 with he | he
    · exact hmap u v he
    · exact (hmap v u he).symm
  · intro u v huv
    change f u = f v at huv
    apply Fin.ext
    rcases (hf u).2 with hu | ⟨r, hr, hu, hru⟩ <;>
      rcases (hf v).2 with hv | ⟨s, hs, hv, hsv⟩
    · have := congrFun (hu.symm.trans (huv.trans hv)) 0
      dsimp [absent] at this
      omega
    · have := congrFun (hu.symm.trans (huv.trans hsv)) 0
      dsimp [absent, point] at this
      omega
    · have := congrFun (hru.symm.trans (huv.trans hv)) 0
      dsimp [absent, point] at this
      omega
    · exact hu.trans (((h.1 r hr s hs).mpr (hru.symm.trans (huv.trans hsv))).trans hv.symm)

/-! ### Compressing the occupied levels -/

private def level (S : Finset ℤ) (a : ℤ) : ℕ := (S.filter (· < a)).card

private theorem level_step {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) :
    level S (a + 1) = level S a + 1 := by
  have h : S.filter (· < a + 1) = insert a (S.filter (· < a)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases h : b = a
    · simp [h, ha]
    · simp only [h, false_or, and_congr_right_iff]
      intro _
      omega
  rw [level, h, Finset.card_insert_of_notMem (by simp), level]

private theorem level_inj {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (he : level S a = level S b) : a = b := by
  have strict {x y : ℤ} (hx : x ∈ S) (h : x < y) : level S x < level S y := by
    rw [Nat.lt_iff_add_one_le, ← level_step hx]
    apply Finset.card_le_card
    exact Finset.monotone_filter_right _ (fun _ _ h' => by omega)
  exact le_antisymm (not_lt.mp fun h => (strict hb h).ne he.symm)
    (not_lt.mp fun h => (strict ha h).ne he)

private theorem level_adj (S : Fin 3 → Finset ℤ) {p q : Site 3}
    (hp : ∀ j, p j ∈ S j) (hq : ∀ j, q j ∈ S j) (h : (hypercubicLattice 3).Adj p q) :
    (hypercubicLattice 3).Adj (fun j => level (S j) (p j)) (fun j => level (S j) (q j)) := by
  rw [hypercubicLattice_adj] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : (p j - q j).natAbs ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun i => (p i - q i).natAbs) (fun _ _ => Nat.zero_le _) hj
  rcases show p j = q j ∨ p j = q j + 1 ∨ q j = p j + 1 by omega with he | he | he
  · simp [he]
  · rw [he, level_step (hq j)]
    omega
  · rw [he, level_step (hp j)]
    omega

private def record (v : ℕ) (p : Fin 3 → ℕ) : Record := (v, p 0, p 1, p 2)

private theorem record_point (v : ℕ) (p : Fin 3 → ℕ) :
    point (record v p) = fun j => (p j : ℤ) := by
  funext j
  fin_cases j <;> rfl

private theorem placement_complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : PartialThreeDimensionalGridFeasible (n, es)) :
    ∃ rs, Placement es rs ∧ (bitEncode rs).length ≤ 50 * ((bitEncode (n, es)).length + 1) ^ 2 := by
  obtain ⟨f⟩ := hf
  let vs := es.map Prod.fst ++ es.map Prod.snd
  let F (v : ℕ) : Site 3 := if h : v < n then f.toHom ⟨v, h⟩ else 0
  let S (j : Fin 3) := (vs.map fun v => F v j).toFinset
  let P (v : ℕ) (j : Fin 3) := level (S j) (F v j)
  let R (v : ℕ) := record v (P v)
  have hv (v : ℕ) (h : v ∈ vs) : v < n := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hm (v : ℕ) (h : v ∈ vs) (j : Fin 3) : F v j ∈ S j :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, h, rfl⟩)
  refine ⟨vs.map R, ⟨?_, ?_⟩, ?_⟩
  · intro r hr s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hs
    change u = v ↔ point (R u) = point (R v)
    refine ⟨fun h => congrArg (point ∘ R) h, fun h => ?_⟩
    have he : F u = F v := by
      funext j
      apply level_inj (hm u hu j) (hm v hv' j)
      simp only [R, record_point] at h
      exact_mod_cast congrFun h j
    simp only [F, hv u hu, hv v hv', ↓reduceDIte] at he
    exact congrArg Fin.val (f.injective he)
  · intro e he
    have hu : e.1 ∈ vs := List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hv' : e.2 ∈ vs := List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    refine ⟨R e.1, List.mem_map_of_mem hu, rfl, R e.2, List.mem_map_of_mem hv', rfl, ?_⟩
    simp only [R, record_point]
    apply level_adj S (hm _ hu) (hm _ hv')
    simp only [F, hv _ hu, hv _ hv', ↓reduceDIte]
    exact f.toHom.map_rel' ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  · let N := (bitEncode (n, es)).length
    have hvs : vs.length ≤ 2 * N := by
      have he : es.length ≤ N := (PolyRaw.length_le_encode_list es).trans
        (PolyRaw.length_encode_snd_le (n, es))
      simp only [vs, List.length_append, List.length_map]
      omega
    have hp (v : ℕ) (j : Fin 3) : (P v j).size ≤ 2 * N := by
      refine (Nat.size_le.mpr Nat.lt_two_pow_self).trans ?_
      apply (Finset.card_filter_le _ _).trans
      exact (List.toFinset_card_le _).trans (by simpa using hvs)
    refine (PolyRaw.length_encode_list_le _ (11 * N + 3) ?_).trans ?_
    · intro r hr
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hr
      have hn : 2 * n.size ≤ N := by
        simp only [N, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
        omega
      have := Nat.size_le_size (hv v hv').le
      have h₀ := hp v 0
      have h₁ := hp v 1
      have h₂ := hp v 2
      simp only [R, record, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map]
      exact (Nat.mul_le_mul_right _ hvs).trans (by nlinarith)

/-- **PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialThreeDimensionalGridRecognition_mem_NP :
    partialThreeDimensionalGridRecognitionDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cr := polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat cp)
  have dr := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat dp)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_list cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list dp))
    (polyCanonical_list cr) (polyDecodable_list dr)
    (P := fun i => WellFormed i ∧ PartialThreeDimensionalGridFeasible i) ?_ polyCheck ?_
    (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x <;>
      simp [partialThreeDimensionalGridRecognitionDec, hx]
  · rintro ⟨n, es⟩ rs h
    simp only [check, decide_eq_true_eq] at h
    exact ⟨h.1, placement_sound h.2⟩
  · rintro ⟨n, es⟩ ⟨hw, hf⟩
    obtain ⟨rs, hp, hb⟩ := placement_complete hw hf
    refine ⟨rs, ?_, by simpa using hb⟩
    simp only [check, decide_eq_true_eq]
    exact ⟨hw, hp⟩

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
