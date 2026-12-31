/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# 2-DIMENSIONAL BANDWIDTH belongs to NP

A certificate is a list of triples `(vertex, x, y)` of natural numbers. The verifier checks
that the instance is well formed, that two records have the same vertex exactly when they have the
same position and that each edge has both endpoints recorded at grid distance at most the given
bound. Vertices outside the edge list need no records. A yes-instance whose encoding has `s` bits
has an accepted certificate of at most `10 (s + 1)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

open MetaMathlibExt BitstringEncoding
open Bandwidth (BandwidthInstance WellFormed)
open StatMech.Lattice (Site)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Row := ℕ × ℕ × ℕ

private def site (p : ℕ × ℕ) : Site 2 := fun j => if j = 0 then p.1 else p.2

-- The `ℓ¹` distance of two sites with natural-number coordinates, computed in `ℕ`.
private theorem sum_site (p q : ℕ × ℕ) :
    ∑ j, (site p j - site q j).natAbs = Nat.dist p.1 q.1 + Nat.dist p.2 q.2 := by
  simp only [Fin.sum_univ_two, site, one_ne_zero, ↓reduceIte, Nat.dist]
  omega

private abbrev Valid (es : List (ℕ × ℕ)) (k : ℕ) (rs : List Row) : Prop :=
  (∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 ↔ a.2 = b.2) ∧
  ∀ e ∈ es, ∃ a ∈ rs, ∃ b ∈ rs, a.1 = e.1 ∧ b.1 = e.2 ∧
    Nat.dist a.2.1 b.2.1 + Nat.dist a.2.2 b.2.2 ≤ k

variable {n k : ℕ} {es : List (ℕ × ℕ)} {rs : List Row}

/-! ### Extending a sparse placement -/

private theorem sound (hr : Valid es k rs) : TwoDimensionalBandwidthFeasible (n, es, k) := by
  classical
  let recorded (v : Fin n) := ∃ p, (v.val, p) ∈ rs
  let f (v : Fin n) : Site 2 :=
    if h : recorded v then site h.choose else fun _ => -((v.val : ℤ) + 1)
  have read (v : Fin n) (a : Row) (ha : a ∈ rs) (hv : a.1 = v.val) : f v = site a.2 := by
    have h : recorded v := ⟨a.2, hv ▸ ha⟩
    simp only [f, h, ↓reduceDIte]
    exact congrArg site ((hr.1 _ h.choose_spec a ha).mp hv.symm)
  have edge (u v : Fin n) (he : (u.val, v.val) ∈ es) :
      ∑ j, (f u j - f v j).natAbs ≤ k := by
    obtain ⟨a, ha, b, hb, hu, hv, h⟩ := hr.2 _ he
    rwa [read u a ha hu, read v b hb hv, sum_site]
  refine ⟨f, ?_, fun u v h => ?_⟩
  · intro u v huv
    have hx := congrFun huv 0
    have hy := congrFun huv 1
    apply Fin.ext
    by_cases hu : recorded u <;> by_cases hv : recorded v <;>
      simp only [f, hu, hv, ↓reduceDIte, site, one_ne_zero, ↓reduceIte, Nat.cast_inj] at hx hy
    · exact (hr.1 _ hu.choose_spec _ hv.choose_spec).mpr (Prod.ext hx hy)
    all_goals omega
  · rcases h.2 with h | h
    · exact edge u v h
    · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (edge v u h)
      rw [← Int.natAbs_neg, neg_sub]

/-! ### Compressing an arbitrary integer placement -/

private theorem compress (f : Fin n → ℤ) : ∃ g : Fin n → ℕ,
    (∀ u, g u ≤ n) ∧ (∀ u v, g u = g v → f u = f v) ∧
    ∀ u v, ((g u : ℤ) - g v).natAbs ≤ (f u - f v).natAbs := by
  let s := Finset.univ.image f
  let below (u : Fin n) := s.filter (· < f u)
  let g (u : Fin n) := (below u).card
  have step (u v : Fin n) (h : f u < f v) : g u < g v ∧ g v - g u ≤ (f v - f u).toNat := by
    have sub : below u ⊆ below v := fun x hx => by
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hs, hl.trans h⟩
    have diff : below v \ below u ⊆ Finset.Ico (f u) (f v) := by
      intro x hx
      obtain ⟨hv, hu⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt fun h' => hu (Finset.mem_filter.mpr ⟨hs, h'⟩), hl⟩
    refine ⟨Finset.card_lt_card ⟨sub, fun back => ?_⟩, ?_⟩
    · have hm : f u ∈ s := Finset.mem_image_of_mem f (Finset.mem_univ u)
      exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨hm, h⟩))).2
    · simpa only [Finset.card_sdiff_of_subset sub, Int.card_Ico] using Finset.card_le_card diff
  refine ⟨g, fun u => (Finset.card_filter_le _ _).trans ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := f)
  · intro u v he
    rcases lt_trichotomy (f u) (f v) with h | h | h
    · exact ((step u v h).1.ne he).elim
    · exact h
    · exact ((step v u h).1.ne he.symm).elim
  · intro u v
    by_cases h : f u = f v
    · simp [g, below, h]
    rcases lt_or_gt_of_ne h with h | h
    · have := step u v h
      omega
    · have := step v u h
      omega

private theorem complete (hw : WellFormed (n, es, k))
    (hf : TwoDimensionalBandwidthFeasible (n, es, k)) :
    ∃ rs, Valid es k rs ∧ rs.length = 2 * es.length ∧
      ∀ a ∈ rs, a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n := by
  obtain ⟨f, hinj, hdist⟩ := hf
  obtain ⟨x, bx, ix, dx⟩ := compress (n := n) fun u => f u 0
  obtain ⟨y, by', iy, dy⟩ := compress (n := n) fun u => f u 1
  let pos (v : Fin n) := (x v, y v)
  have inj : Function.Injective pos := by
    intro u v h
    apply hinj
    funext j
    fin_cases j
    · exact ix u v (congrArg Prod.fst h)
    · exact iy u v (congrArg Prod.snd h)
  let vs := es.map Prod.fst ++ es.map Prod.snd
  have bound (v : ℕ) (hv : v ∈ vs) : v < n := by
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  let row (v : ℕ) : Row := (v, if h : v < n then pos ⟨v, h⟩ else (0, 0))
  refine ⟨vs.map row, ⟨?_, ?_⟩, by simp [vs, two_mul], ?_⟩
  · simp only [List.forall_mem_map]
    intro u hu v hv
    simp only [row, bound u hu, bound v hv, ↓reduceDIte, inj.eq_iff, Fin.mk.injEq]
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have d := hdist u v ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    refine ⟨row e.1, List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem he)),
      row e.2, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem he)), rfl, rfl, ?_⟩
    rw [Fin.sum_univ_two] at d
    rw [← sum_site, Fin.sum_univ_two]
    simpa [row, hu, hv, pos, site, u, v] using (Nat.add_le_add (dx u v) (dy u v)).trans d
  · simp only [List.forall_mem_map]
    intro v hv
    have h := bound v hv
    simp only [row, h, ↓reduceDIte, pos]
    exact ⟨h.le, bx _, by' _⟩

-- A list of `2 |es|` records with all entries at most `n` has an encoding of length at most
-- `10 (s + 1) ^ 2`, where `s` is the length of the encoding of `(n, es, k)`.
private theorem witness_length (hl : rs.length = 2 * es.length)
    (hb : ∀ a ∈ rs, a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 ≤ n) :
    (bitEncode rs).length ≤ 10 * ((bitEncode (n, es, k)).length + 1) ^ 2 := by
  have h := PolyRaw.length_encode_list_le rs (5 * (bitEncode n).length + 2) fun a ha => by
    obtain ⟨hu, hx, hy⟩ := hb a ha
    have := PolyRaw.length_encode_nat_mono hu
    have := PolyRaw.length_encode_nat_mono hx
    have := PolyRaw.length_encode_nat_mono hy
    simp only [PolyRaw.length_encode_prod]
    omega
  have hs := PolyRaw.length_encode_prod (n, es, k)
  have he := (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_fst_le (es, k))
  dsimp only at hs
  rw [hl] at h
  nlinarith

/-! ### The verifier on decoded instances and certificates -/

private local instance instDecidableWellFormed (i : BandwidthInstance) :
    Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

private def check (i : BandwidthInstance) (rs : List Row) : Bool :=
  decide (WellFormed i ∧ Valid i.2.1 i.2.2 rs)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : BandwidthInstance × List Row => check z.1 z.2 := by
  simp only [check, WellFormed, Valid, Nat.dist, ne_eq, ← List.dedup_eq_self, ← decide_eq_decide,
    Bool.decide_and, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **2-DIMENSIONAL BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoDimensionalBandwidth_mem_NP :
    twoDimensionalBandwidthDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_list (polyCanonical_prod cn cp)) (polyDecodable_list (polyDecodable_prod dn dp))
    (P := fun i => WellFormed i ∧ TwoDimensionalBandwidthFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => (of_decide_eq_true h).imp_right sound)
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) fun i ⟨hw, hf⟩ => ?_
  · unfold twoDimensionalBandwidthDec
    cases bitDecode (α := BandwidthInstance) x <;> simp
  · obtain ⟨rs, hr, hl, hb⟩ := complete hw hf
    exact ⟨rs, decide_eq_true ⟨hw, hr⟩, by simpa using witness_length hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
