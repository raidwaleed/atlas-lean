/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TEMPORAL CONSTRAINT SATISFACTION belongs to NP

A certificate gives a positive common denominator, an origin, and a table of natural-number
coordinates for the variables occurring in the constraints. Each entry represents its coordinate
minus the origin, divided by the common denominator. The verifier checks each disjunction against
the same table, and rejects malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

@[expose] public section

/-- A rational endpoint `(p, m, d)`, standing for `(p - m) / d`. -/
abbrev Endpoint := ℕ × ℕ × ℕ

/-- The value `(p - m) / d` of an endpoint. -/
def Endpoint.val (e : Endpoint) : ℚ := ((e.1 : ℤ) - e.2.1 : ℚ) / e.2.2

/-- An instance: the number `n` of variables, unary constraints `(i, intervals)`, and binary
constraints `(i, j, intervals)`, each interval a pair of endpoints `(a, b)`. -/
abbrev TemporalConstraintSatisfactionInstance :=
  ℕ × List (ℕ × List (Endpoint × Endpoint)) × List (ℕ × ℕ × List (Endpoint × Endpoint))

/-- An interval `[a, b]` is well formed: positive denominators and `a ≤ b`. -/
def IntervalOK (I : Endpoint × Endpoint) : Prop :=
  0 < I.1.2.2 ∧ 0 < I.2.2.2 ∧ I.1.val ≤ I.2.val

/-- Well-formedness of an instance: every constraint is on variables `< n`, and every interval
is well formed. -/
def WellFormed (i : TemporalConstraintSatisfactionInstance) : Prop :=
  (∀ c ∈ i.2.1, c.1 < i.1 ∧ ∀ I ∈ c.2, IntervalOK I) ∧
    ∀ c ∈ i.2.2, c.1 < i.1 ∧ c.2.1 < i.1 ∧ ∀ I ∈ c.2.2, IntervalOK I

/-- A real value lies in one of the intervals of a constraint. -/
def InSome (x : ℝ) (Is : List (Endpoint × Endpoint)) : Prop :=
  ∃ I ∈ Is, (I.1.val : ℝ) ≤ x ∧ x ≤ (I.2.val : ℝ)

/-- The network is consistent: some real assignment `X` satisfies, for each listed unary entry
`(i, A)`, that `Xᵢ` lies in one of the intervals of `A`, and, for each listed binary entry
`(i, j, B)`, that `Xⱼ - Xᵢ` lies in one of the intervals of `B`. The conditions are quantified
over each listed entry: the intervals of separate entries on one variable or pair are not
pooled. One assignment `X` serves every entry, so an absent entry imposes no direct constraint;
other entries can still restrict the variable or difference. -/
def TemporalConstraintSatisfactionFeasible
    (i : TemporalConstraintSatisfactionInstance) : Prop :=
  ∃ X : ℕ → ℝ, (∀ c ∈ i.2.1, InSome (X c.1) c.2) ∧
    ∀ c ∈ i.2.2, InSome (X c.2.1 - X c.1) c.2.2

open Classical in
/-- TEMPORAL CONSTRAINT SATISFACTION as a decision problem over bitstrings. -/
noncomputable def temporalConstraintSatisfactionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TemporalConstraintSatisfactionInstance) x with
  | some i => decide (WellFormed i ∧ TemporalConstraintSatisfactionFeasible i)
  | none => false

end

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Inst := TemporalConstraintSatisfactionInstance
private abbrev Intervals := List (Endpoint × Endpoint)
private abbrev Row := ℕ × ℕ
private abbrev Cert := ℕ × ℕ × List Row

private def covered (x y d : ℕ) (l : Intervals) : Prop :=
  ∃ I ∈ l, IntervalOK (I.1, (y, x, d)) ∧ IntervalOK ((y, x, d), I.2)

private def check (i : Inst) (w : Cert) : Prop :=
  WellFormed i ∧ 0 < w.1 ∧
  (∀ p ∈ w.2.2, ∀ q ∈ w.2.2, p.1 = q.1 → p.2 = q.2) ∧
  (∀ c ∈ i.2.1, ∃ p ∈ w.2.2, p.1 = c.1 ∧ covered w.2.1 p.2 w.1 c.2) ∧
  ∀ c ∈ i.2.2, ∃ p ∈ w.2.2, ∃ q ∈ w.2.2,
    p.1 = c.1 ∧ q.1 = c.2.1 ∧ covered p.2 q.2 w.1 c.2.2

private theorem cast_val (e : Endpoint) :
    (e.val : ℝ) = ((e.1 : ℝ) - e.2.1) / e.2.2 := by
  simp [Endpoint.val]

private theorem covered_iff {x y d : ℕ} {l : Intervals} (hd : 0 < d)
    (hl : ∀ I ∈ l, IntervalOK I) :
    covered x y d l ↔ InSome (((y : ℝ) - x) / d) l := by
  rw [← cast_val (y, x, d)]
  unfold covered InSome
  refine exists_congr fun I => and_congr_right fun hI => ?_
  obtain ⟨ha, hb, -⟩ := hl I hI
  simp only [IntervalOK, ha, hb, hd, true_and, Rat.cast_le]

private theorem sound {i : Inst} {w : Cert} (h : check i w) :
    WellFormed i ∧ TemporalConstraintSatisfactionFeasible i := by
  classical
  obtain ⟨hw, hd, hu, ha, hb⟩ := h
  let f (j : ℕ) := if h : ∃ k, (j, k) ∈ w.2.2 then h.choose else 0
  have hf (p : Row) (hp : p ∈ w.2.2) : f p.1 = p.2 := by
    have ex : ∃ k, (p.1, k) ∈ w.2.2 := ⟨_, hp⟩
    rw [show f p.1 = ex.choose by simp [f, ex]]
    exact hu _ ex.choose_spec p hp rfl
  refine ⟨hw, fun j => ((f j : ℝ) - w.2.1) / w.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, he, hi⟩ := ha c hc
    dsimp only
    rw [← he, hf p hp]
    exact (covered_iff hd (hw.1 c hc).2).mp hi
  · intro c hc
    obtain ⟨p, hp, q, hq, he, he', hi⟩ := hb c hc
    dsimp only
    rw [← he, ← he', hf p hp, hf q hq, ← sub_div, sub_sub_sub_cancel_right]
    exact (covered_iff hd (hw.2 c hc).2.2).mp hi

/-! ### The verifier -/

private instance instDecidableCheck (i : Inst) (w : Cert) : Decidable (check i w) := by
  unfold check WellFormed covered IntervalOK
  infer_instance

private theorem interval_iff (I : Endpoint × Endpoint) :
    IntervalOK I ↔ 0 < I.1.2.2 ∧ 0 < I.2.2.2 ∧
      I.1.1 * I.2.2.2 + I.2.2.1 * I.1.2.2 ≤ I.2.1 * I.1.2.2 + I.1.2.1 * I.2.2.2 := by
  refine and_congr_right fun ha => and_congr_right fun hb => ?_
  simp only [Endpoint.val, Int.cast_natCast, div_le_div_iff₀ (by exact_mod_cast ha :
    (0 : ℚ) < I.1.2.2) (by exact_mod_cast hb : (0 : ℚ) < I.2.2.2), sub_mul]
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  norm_cast

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun p : Inst × Cert => decide (check p.1 p.2) := by
  simp only [check, WellFormed, covered, interval_iff, Bool.decide_and, List.decide_forall_mem,
    List.decide_exists_mem]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-! ### Clearing denominators -/

private def ends (l : Intervals) := l.flatMap fun I => [I.1, I.2]

private def endpoints (i : Inst) :=
  i.2.1.flatMap (fun c => ends c.2) ++ i.2.2.flatMap (fun c => ends c.2.2)

-- If every `f a` has an encoding no longer than the frame of `a` in a list, then the encoding of
-- `l.flatMap f` is no longer than that of `l`.
private theorem length_flatMap_le {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    {f : A → List B} (h : ∀ a, (bitEncode (f a)).length ≤ 2 * (bitEncode a).length + 1)
    (l : List A) : (bitEncode (l.flatMap f)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.flatMap_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
    exact Nat.add_le_add (h a) ih

private theorem length_ends_le (l : Intervals) :
    (bitEncode (ends l)).length ≤ (bitEncode l).length :=
  length_flatMap_le (fun I => by
    simp only [length_bitEncode_cons, length_bitEncode_prod I, PolyRaw.encode_nil, List.length_nil]
    omega) l

private theorem length_endpoints_le (i : Inst) :
    (bitEncode (endpoints i)).length ≤ (bitEncode i).length := by
  have hu : (bitEncode (i.2.1.flatMap fun c => ends c.2)).length ≤ (bitEncode i.2.1).length :=
    length_flatMap_le (fun c => by
      have := length_ends_le c.2
      rw [length_bitEncode_prod c]
      omega) _
  have hb : (bitEncode (i.2.2.flatMap fun c => ends c.2.2)).length ≤ (bitEncode i.2.2).length :=
    length_flatMap_le (fun c => by
      have := length_ends_le c.2.2
      rw [length_bitEncode_prod c, length_bitEncode_prod c.2]
      omega) _
  rw [endpoints, PolyRaw.encode_append, List.length_append, length_bitEncode_prod i,
    length_bitEncode_prod i.2]
  omega

private theorem size_fields_le (e : Endpoint) : e.1.size ≤ (bitEncode e).length ∧
    e.2.1.size ≤ (bitEncode e).length ∧ e.2.2.size ≤ (bitEncode e).length := by
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem scale_exists (es : List Endpoint) :
    ∃ d : ℕ, 0 < d ∧ d < 2 ^ ((bitEncode es).length + 1) ∧
      ∀ e ∈ es, 0 < e.2.2 → e.2.2 ∣ d := by
  induction es with
  | nil => exact ⟨1, by simp⟩
  | cons e es ih =>
    obtain ⟨d, hd, hsize, hdiv⟩ := ih
    have hf : max 1 e.2.2 < 2 ^ (2 * (bitEncode e).length + 1) := Nat.size_le.mp (by
      have := (size_fields_le e).2.2
      rcases max_choice 1 e.2.2 with h | h <;> simp only [h, Nat.size_one] <;> omega)
    refine ⟨max 1 e.2.2 * d, by positivity, ?_, ?_⟩
    · rw [length_bitEncode_cons, add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hf hsize
    · intro f h hpos
      rcases List.mem_cons.mp h with rfl | hm
      · rw [max_eq_right hpos]; exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (hdiv f hm hpos) _

-- Integer bounds for the scaled endpoint, including negative endpoints.
private theorem scaled {e : Endpoint} {d N : ℕ} (hp : 0 < e.2.2) (hd : e.2.2 ∣ d)
    (hw : (bitEncode e).length ≤ N) :
    ∃ z : ℤ, (e.val : ℝ) * d = z ∧ -(↑(2 ^ N * d : ℕ) : ℤ) ≤ z ∧ z ≤ ↑(2 ^ N * d : ℕ) := by
  obtain ⟨k, rfl⟩ := hd
  have h₁ : e.1 ≤ 2 ^ N := (Nat.size_le.mp ((size_fields_le e).1.trans hw)).le
  have h₂ : e.2.1 ≤ 2 ^ N := (Nat.size_le.mp ((size_fields_le e).2.1.trans hw)).le
  have hk := Nat.le_mul_of_pos_left k hp
  have h₃ := Nat.mul_le_mul h₁ hk
  have h₄ := Nat.mul_le_mul h₂ hk
  refine ⟨((e.1 * k : ℕ) : ℤ) - ↑(e.2.1 * k), ?_, by omega, by omega⟩
  rw [cast_val]
  push_cast
  field_simp

/-! ### Compressing the scaled assignment -/

-- Give every occupied point a window of M consecutive integers. Rank in the union of
-- these windows preserves all differences of magnitude at most M between occupied points.
private def windows (t : Finset ℤ) (M : ℕ) := t.biUnion fun a => Finset.Ico a (a + M)

private def coord (s : Finset ℤ) (a : ℤ) := (s.filter (· < a)).card

private theorem coord_le (t : Finset ℤ) (M : ℕ) (a : ℤ) :
    coord (windows t M) a ≤ t.card * M := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
  simp [Int.card_Ico]

private theorem coord_sub_of_le {t : Finset ℤ} {M : ℕ} {a b : ℤ}
    (ha : a ∈ t) (hab : a ≤ b) (hb : b - a ≤ M) :
    (coord (windows t M) b : ℤ) - coord (windows t M) a = b - a := by
  let s := windows t M
  have hs : s.filter (· < a) ⊆ s.filter (· < b) :=
    fun _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans_le hab⟩
  have he : s.filter (· < b) \ s.filter (· < a) = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h, hx⟩, hn⟩
      exact ⟨le_of_not_gt fun h' => hn ⟨h, h'⟩, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_Ico.mpr ⟨h, by omega⟩⟩, hx⟩,
        fun h' => h.not_gt h'.2⟩
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [he, Int.card_Ico] at hc
  change ((s.filter (· < b)).card : ℤ) - (s.filter (· < a)).card = _
  omega

private theorem coord_sub {t : Finset ℤ} {M : ℕ} {a b : ℤ} (ha : a ∈ t) (hb : b ∈ t)
    (h₁ : -(M : ℤ) ≤ b - a) (h₂ : b - a ≤ M) :
    (coord (windows t M) b : ℤ) - coord (windows t M) a = b - a := by
  rcases le_total a b with h | h
  · exact coord_sub_of_le ha h h₂
  · have := coord_sub_of_le (M := M) hb h (by omega)
    omega

private theorem rounded {x y : ℝ} {a b : ℤ}
    (ha : (a : ℝ) ≤ y - x) (hb : y - x ≤ (b : ℝ)) :
    a ≤ ⌊y⌋ - ⌊x⌋ ∧ ⌊y⌋ - ⌊x⌋ ≤ b := by
  have h₁ := Int.floor_mono (show x + a ≤ y by linarith)
  have h₂ := Int.floor_mono (show y ≤ x + b by linarith)
  rw [Int.floor_add_intCast] at h₁ h₂
  omega

private theorem compress {x y : ℝ} {l : Intervals} {d N : ℕ} {t : Finset ℤ}
    (hd : 0 < d) (hx : ⌊x * d⌋ ∈ t) (hy : ⌊y * d⌋ ∈ t)
    (hl : ∀ I ∈ l, IntervalOK I)
    (hs : ∀ e ∈ ends l, 0 < e.2.2 → e.2.2 ∣ d ∧ (bitEncode e).length ≤ N)
    (h : InSome (y - x) l) :
    covered (coord (windows t (2 ^ N * d)) ⌊x * d⌋)
      (coord (windows t (2 ^ N * d)) ⌊y * d⌋) d l := by
  apply (covered_iff hd hl).mpr
  obtain ⟨I, hI, ha, hb⟩ := h
  obtain ⟨hp, hq, -⟩ := hl I hI
  obtain ⟨da, wa⟩ := hs I.1 (List.mem_flatMap.mpr ⟨I, hI, by simp⟩) hp
  obtain ⟨db, wb⟩ := hs I.2 (List.mem_flatMap.mpr ⟨I, hI, by simp⟩) hq
  obtain ⟨a, ea, la, -⟩ := scaled hp da wa
  obtain ⟨b, eb, -, ub⟩ := scaled hq db wb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha' := mul_le_mul_of_nonneg_right ha hd'.le
  have hb' := mul_le_mul_of_nonneg_right hb hd'.le
  rw [ea, sub_mul] at ha'
  rw [eb, sub_mul] at hb'
  obtain ⟨h₁, h₂⟩ := rounded ha' hb'
  have he := coord_sub hx hy (la.trans h₁) (h₂.trans ub)
  refine ⟨I, hI, (le_div_iff₀ hd').mpr ?_, (div_le_iff₀ hd').mpr ?_⟩
  · rw [ea]; exact_mod_cast h₁.trans_eq he.symm
  · rw [eb]; exact_mod_cast he.trans_le h₂

/-! ### Short certificates -/

private def keys (i : Inst) :=
  i.2.1.map Prod.fst ++ i.2.2.map Prod.fst ++ i.2.2.map (fun c => c.2.1)

private theorem keys_length (i : Inst) : (keys i).length ≤ 3 * (bitEncode i).length := by
  have hu := length_le_length_bitEncode i.2.1
  have hb := length_le_length_bitEncode i.2.2
  simp only [keys, List.length_append, List.length_map, length_bitEncode_prod i,
    length_bitEncode_prod i.2]
  omega

private theorem key_size {i : Inst} (hw : WellFormed i) {j : ℕ} (hj : j ∈ keys i) :
    j.size ≤ (bitEncode i).length := by
  have hj' : j < i.1 := by
    simp only [keys, List.mem_append, List.mem_map] at hj
    rcases hj with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact (hw.1 _ hc).1
    · exact (hw.2 _ hc).1
    · exact (hw.2 _ hc).2.1
  have := Nat.size_le_size hj'.le
  rw [length_bitEncode_prod i, BinaryNatEncoding.length_bitEncode]
  omega

private theorem coord_size {t : Finset ℤ} {N d : ℕ} (ht : t.card ≤ 3 * N + 1)
    (hd : d < 2 ^ (N + 1)) (a : ℤ) : (coord (windows t (2 ^ N * d)) a).size ≤ 5 * N + 2 := by
  rw [Nat.size_le, show 5 * N + 2 = 3 * N + 1 + (N + (N + 1)) by omega,
    pow_add, pow_add _ N (N + 1)]
  exact (coord_le _ _ _).trans_lt (Nat.mul_lt_mul_of_lt_of_lt (ht.trans_lt Nat.lt_two_pow_self)
    (Nat.mul_lt_mul_of_pos_left hd (by positivity)))

private theorem cert_length {i : Inst} (hw : WellFormed i) {d o : ℕ}
    (hd : d < 2 ^ ((bitEncode i).length + 1)) (ho : o.size ≤ 5 * (bitEncode i).length + 2)
    (f : ℕ → ℕ) (hf : ∀ j, (f j).size ≤ 5 * (bitEncode i).length + 2) :
    (bitEncode (d, o, (keys i).map fun j => (j, f j))).length ≤
      50 * ((bitEncode i).length + 1) ^ 2 := by
  have hl := keys_length i
  have hh := length_bitEncode_list_le (l := (keys i).map fun j => (j, f j))
    (m := 7 * (bitEncode i).length + 3) (by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have := key_size hw hj
      have := hf j
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only
      omega)
  rw [List.length_map] at hh
  rw [length_bitEncode_prod (d, _), length_bitEncode_prod (o, _)]
  simp only [BinaryNatEncoding.length_bitEncode]
  nlinarith only [hh.trans (Nat.mul_le_mul_right _ hl), ho, Nat.size_le.mpr hd]

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : TemporalConstraintSatisfactionFeasible i) :
    ∃ w : Cert, check i w ∧ (bitEncode w).length ≤ 50 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨X, hu, hb⟩ := hf
  obtain ⟨d, hd, hd', hdiv⟩ := scale_exists (endpoints i)
  have he := length_endpoints_le i
  have hsize := hd'.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ he))
  have hs (e) (hm : e ∈ endpoints i) (hp : 0 < e.2.2) :
      e.2.2 ∣ d ∧ (bitEncode e).length ≤ (bitEncode i).length :=
    ⟨hdiv e hm hp, by have := length_bitEncode_le_of_mem hm; omega⟩
  let z (j : ℕ) := ⌊X j * d⌋
  let t := insert (0 : ℤ) ((keys i).toFinset.image z)
  let g := coord (windows t (2 ^ (bitEncode i).length * d))
  let f (j : ℕ) := g (z j)
  have ht : t.card ≤ 3 * (bitEncode i).length + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((List.toFinset_card_le _).trans (keys_length i))) _)
  have hz (j) (hj : j ∈ keys i) : z j ∈ t :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (List.mem_toFinset.mpr hj))
  let rows := (keys i).map fun j => (j, f j)
  have hr (j) (hj : j ∈ keys i) : (j, f j) ∈ rows := List.mem_map_of_mem hj
  refine ⟨(d, g 0, rows), ⟨hw, hd, ?_, ?_, ?_⟩,
    cert_length hw hsize (coord_size ht hsize _) f (fun _ => coord_size ht hsize _)⟩
  · intro p hp q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact congrArg f
  · intro c hc
    have hj : c.1 ∈ keys i := List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem hc))
    refine ⟨_, hr _ hj, rfl, ?_⟩
    have h₀ : ⌊(0 : ℝ) * d⌋ ∈ t := by simp [t]
    have hc' := compress (N := (bitEncode i).length) hd h₀ (hz _ hj) (hw.1 c hc).2
      (fun e he => hs e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, he⟩)))
      (by simpa using hu c hc)
    simpa [f, g, z] using hc'
  · intro c hc
    have hj : c.1 ∈ keys i := List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem hc))
    have hk : c.2.1 ∈ keys i := List.mem_append_right _ (List.mem_map_of_mem hc)
    refine ⟨_, hr _ hj, _, hr _ hk, rfl, rfl, ?_⟩
    exact compress hd (hz _ hj) (hz _ hk) (hw.2 c hc).2.2
      (fun e he => hs e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))) (hb c hc)

/-! ### Membership in NP -/

/-- **TEMPORAL CONSTRAINT SATISFACTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem temporalConstraintSatisfaction_mem_NP :
    temporalConstraintSatisfactionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have de := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have cu := polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod ce ce))
  have du := polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod de de))
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cu)
      (polyCanonical_list (polyCanonical_prod cn cu))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list du)
      (polyDecodable_list (polyDecodable_prod dn du))))
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn))))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn))))
    (P := fun i => WellFormed i ∧ TemporalConstraintSatisfactionFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (50 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := Inst) x <;> simp [temporalConstraintSatisfactionDec, h]
  · obtain ⟨w, hc, hl⟩ := complete h.1 h.2
    exact ⟨w, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
