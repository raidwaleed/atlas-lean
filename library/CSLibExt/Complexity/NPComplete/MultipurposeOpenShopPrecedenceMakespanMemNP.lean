/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# NP membership of the unit-time multipurpose open shop with precedence

The certificate contains two matrices of binary numbers (start times and machine indices),
and enumerations of the jobs and stages. The verifier compares the enumerations with ranges
computed from the input list lengths. It never loops up to the machine count or deadline.
Two distinct unit operations sharing a job or machine conflict exactly when their start times
coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The conditions checked on the instance and certificate -/

private abbrev Shop := MultipurposeFlowShopPrecedenceMakespanInstance
private abbrev Grid := List (List ℕ)
private abbrev Plan := (ℕ × List ℕ) × (ℕ × List ℕ) × Grid × Grid

private abbrev dimensions (z : Shop × Plan) : Prop :=
  z.1.2.2.1.length = z.2.1.1 ∧ z.2.1.2 = List.range z.1.2.2.1.length ∧
  z.1.2.1.length = z.2.2.1.1 ∧ z.2.2.1.2 = List.range z.1.2.1.length

private abbrev environment (z : Shop × Plan) : Prop :=
  let μ := z.1.2.1
  let ss := z.2.2.1.2
  0 < z.2.2.1.1 ∧
    (∀ M ∈ μ, ¬ M.length = 0 ∧ ∀ k ∈ M, k < z.1.1) ∧
    (∀ s ∈ ss, ∀ t ∈ ss,
      (∀ k ∈ μ.getD s [], k ∈ μ.getD t []) → (∀ k ∈ μ.getD t [], k ∈ μ.getD s []) → s = t) ∧
    ∀ row ∈ z.1.2.2.1, row.length = z.2.2.1.1 ∧ ∀ p ∈ row, p = 1

private abbrev orderOk (z : Shop × Plan) : Prop :=
  let es := z.1.2.2.2.1
  (∀ e ∈ es, e.1 < z.2.1.1 ∧ e.2 < z.2.1.1 ∧ ¬ e.1 = e.2) ∧
    ∀ e ∈ es, ∀ f ∈ es, e.2 = f.1 → (e.1, f.2) ∈ es

-- Short rows are padded with zeroes. This still defines a total schedule, and all its
-- entries, including the padding, are subject to exactly the same checks.
private def cell (g : Grid) (j s : ℕ) := (g.getD j []).getD s 0

private abbrev slots (z : Shop × Plan) : Prop :=
  let js := z.2.1.2
  let ss := z.2.2.1.2
  let t := cell z.2.2.2.1
  let a := cell z.2.2.2.2
  ∀ j ∈ js, ∀ s ∈ ss,
    a j s ∈ z.1.2.1.getD s [] ∧ t j s < z.1.2.2.2.2 ∧
    ∀ k ∈ js, ∀ u ∈ ss,
      ((j, k) ∈ z.1.2.2.2.1 → t j s < t k u) ∧
      (t j s = t k u → j = k → s = u) ∧
      (t j s = t k u → a j s = a k u → j = k ∧ s = u)

private def valid (z : Shop × Plan) : Bool :=
  decide (dimensions z) && decide (environment z) && decide (orderOk z) && decide (slots z)

private theorem valid_iff (z : Shop × Plan) :
    valid z = true ↔ dimensions z ∧ environment z ∧ orderOk z ∧ slots z := by
  simp [valid, and_assoc]

private theorem poly_valid : PolyRaw valid := by
  unfold valid
  dsimp only [dimensions, environment, orderOk, slots]
  -- Expose list scans even in the antecedents of implications between machine-set tests.
  simp only [↓List.decide_forall_mem, ↓Bool.decide_and, decide_implies, dite_eq_ite,
    ← Bool.cond_decide, decide_not]
  simp only [Bool.cond_eq_ite]
  unfold cell
  fun_prop

/-! ### Meaning of the checks -/

private def plan (i : Shop) (t a : Grid) : Plan :=
  ((i.2.2.1.length, List.range i.2.2.1.length), (i.2.1.length, List.range i.2.1.length), t, a)

private theorem all_range {n : ℕ} {P : ℕ → Prop} :
    (∀ j ∈ List.range n, P j) ↔ ∀ j : Fin n, P j.val := by
  simp only [List.mem_range, Fin.forall_iff]

private theorem sets_distinct (μ : Grid) :
    (∀ s : Fin μ.length, ∀ t : Fin μ.length,
      (∀ k ∈ μ.getD s.val [], k ∈ μ.getD t.val []) →
      (∀ k ∈ μ.getD t.val [], k ∈ μ.getD s.val []) → s.val = t.val) ↔
    (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  simp only [Function.Injective, List.length_map, List.getElem_map, Fin.forall_iff, Fin.mk.injEq]
  constructor
  · intro h s hs t ht he
    apply h s hs t ht <;> rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht]
    · intro k hk
      exact List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk)
    · intro k hk
      exact List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)
  · intro h s hs t ht hst hts
    rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] at hst hts
    apply h s hs t ht
    ext k
    simp only [List.mem_toFinset]
    exact ⟨hst k, hts k⟩

private theorem order_iff (i : Shop) (t a : Grid) :
    orderOk (i, plan i t a) ↔ PrecedenceWellFormed i.2.2.1.length i.2.2.2.1 := by
  dsimp only [orderOk, plan, PrecedenceWellFormed]
  constructor
  · rintro ⟨bounds, close⟩
    refine ⟨fun e he => ⟨(bounds e he).1, (bounds e he).2.1⟩, ?_⟩
    exact { irrefl := fun j hj => (bounds (j.val, j.val) hj).2.2 rfl
            trans := fun j k l h k' => close (j.val, k.val) h (k.val, l.val) k' rfl }
  · rintro ⟨b, h⟩
    constructor
    · rintro ⟨j, k⟩ he
      refine ⟨(b _ he).1, (b _ he).2, ?_⟩
      change j ≠ k
      rintro rfl
      exact h.irrefl (⟨j, (b _ he).1⟩ : Job i) he
    · rintro ⟨j, k⟩ he ⟨k', l⟩ hf (rfl : k = k')
      exact h.trans ⟨j, (b _ he).1⟩ ⟨k, (b _ he).2⟩ ⟨l, (b _ hf).2⟩ he hf

private theorem wellFormed_iff (i : Shop) (t a : Grid) :
    environment (i, plan i t a) ∧ orderOk (i, plan i t a) ↔ WellFormed i := by
  rw [order_iff]
  simp only [environment, plan, all_range, sets_distinct, WellFormed, StagesWellFormed,
    List.length_eq_zero_iff, List.length_pos_iff, forall_and]
  tauto

private def entry (i : Shop) (g : Grid) (j : Job i) (s : Stage i) : ℕ := cell g j s

private def fits (i : Shop) (t a : Job i → Stage i → ℕ) : Prop :=
  ∀ j s, a j s ∈ i.2.1.get s ∧ t j s < i.2.2.2.2 ∧
    ∀ k u, (Prec i.2.2.2.1 j k → t j s < t k u) ∧
      (t j s = t k u → j.val = k.val → s.val = u.val) ∧
      (t j s = t k u → a j s = a k u → j.val = k.val ∧ s.val = u.val)

private theorem slots_iff (i : Shop) (t a : Grid) :
    slots (i, plan i t a) ↔ fits i (entry i t) (entry i a) := by
  simp only [slots, plan, all_range, fits, entry, Prec, List.get_eq_getElem,
    List.getD_eq_getElem _ _ (Fin.isLt _)]

private theorem fits_iff (i : Shop) (t : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    fits i t (fun j s => (a j s).val) ↔
      IsMPMOpenShopPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 t a ∧
        ∀ j, completionTime (fun _ _ => 1) t j ≤ i.2.2.2.2 := by
  simp only [IsMPMOpenShopPrecedenceSchedule, IsMPMOpenShopSchedule,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, completionTime,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Nat.succ_le_iff]
  constructor
  · intro h
    refine ⟨⟨⟨fun j s => (h j s).1, ?_, ?_⟩, ?_⟩, fun j s => (h j s).2.1⟩
    · intro j s u hne he
      exact hne (Fin.ext (((h j s).2.2 j u).2.1 he rfl))
    · intro j s k u hne ha he
      obtain ⟨hj, hs⟩ := ((h j s).2.2 k u).2.2 he (congrArg Fin.val ha)
      exact hne (Prod.ext (Fin.ext hj) (Fin.ext hs))
    · exact fun j k hjk u s => ((h j s).2.2 k u).1 hjk
  · rintro ⟨⟨⟨mem, job, mach⟩, prec⟩, bound⟩ j s
    refine ⟨mem j s, bound j s, fun k u => ⟨fun h => prec j k h u s, ?_, ?_⟩⟩
    · intro he hj
      obtain rfl := Fin.ext hj
      exact congrArg Fin.val (not_ne_iff.mp fun hn => job j s u hn he)
    · intro he ha
      have eq : (j, s) = (k, u) := not_ne_iff.mp fun hn => mach j s k u hn (Fin.ext ha) he
      rw [Prod.mk.injEq] at eq
      simp [eq.1, eq.2]

private theorem sound {i : Shop} {w : Plan} (h : valid (i, w)) :
    WellFormed i ∧ MultipurposeOpenShopPrecedenceMakespanFeasible i := by
  obtain ⟨⟨n, js⟩, ⟨r, ss⟩, t, a⟩ := w
  obtain ⟨dim, env, ord, hs⟩ := (valid_iff _).mp h
  dsimp only [dimensions] at dim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := dim
  have hw := (wellFormed_iff i t a).mp ⟨env, ord⟩
  have hf := (slots_iff i t a).mp hs
  let m : Job i → Stage i → Fin i.1 := fun j s =>
    ⟨entry i a j s, hw.1.2.1 _ (List.get_mem _ s) _ (hf j s).1⟩
  exact ⟨hw, entry i t, m, (fits_iff i _ m).mp hf⟩

private def table {n r : ℕ} (f : Fin n → Fin r → ℕ) : Grid :=
  List.ofFn fun j => List.ofFn (f j)

private theorem entry_table (i : Shop) (f : Job i → Stage i → ℕ) : entry i (table f) = f := by
  funext j s
  simp [entry, cell, table]

private theorem complete {i : Shop} (hw : WellFormed i) {t a : Job i → Stage i → ℕ}
    (hf : fits i t a) : valid (i, plan i (table t) (table a)) := by
  rw [valid_iff]
  have h := (wellFormed_iff i (table t) (table a)).mpr hw
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, h.1, h.2, (slots_iff i _ _).mpr ?_⟩
  rwa [entry_table, entry_table]

/-! ### A cubic bound for the plan constructed from a feasible schedule -/

private theorem table_bound {n r L : ℕ} (f : Fin n → Fin r → ℕ) (hn : n ≤ L) (hr : r ≤ L)
    (h : ∀ j s, (f j s).size ≤ L) :
    (bitEncode (table f)).length ≤ L * (2 * (L * (2 * L + 1)) + 1) := by
  apply (length_bitEncode_list_le (m := L * (2 * L + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hn))
  intro row hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
  apply (length_bitEncode_list_le (m := L) ?_).trans (Nat.mul_le_mul_right _ (by simpa using hr))
  intro y hm
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hm
  rw [BinaryNatEncoding.length_bitEncode]
  exact h j s

private noncomputable def budget : Polynomial ℕ :=
  let x := Polynomial.X
  let row := x * (2 * x + 1)
  4 * (2 * x + 1 + row) + 3 + 3 * (x * (2 * row + 1))

private theorem plan_bound {i : Shop} {t a : Job i → Stage i → ℕ}
    (hf : fits i t a) (ha : ∀ j s, a j s < i.1) :
    (bitEncode (plan i (table t) (table a))).length ≤ budget.eval (bitEncode i).length := by
  set L := (bitEncode i).length with hL
  have sizes : i.2.2.1.length ≤ L ∧ i.2.1.length ≤ L ∧ i.1.size ≤ L ∧ i.2.2.2.2.size ≤ L := by
    have := length_le_length_bitEncode i.2.1
    have := length_le_length_bitEncode i.2.2.1
    simp only [hL, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  obtain ⟨hn, hr, hm, hd⟩ := sizes
  have ht := table_bound t hn hr fun j s => (Nat.size_le_size (hf j s).2.1.le).trans hd
  have hb := table_bound a hn hr fun j s => (Nat.size_le_size (ha j s).le).trans hm
  have enum (n : ℕ) (h : n ≤ L) : (bitEncode (n, List.range n)).length ≤
      2 * L + 1 + L * (2 * L + 1) := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self n
    apply Nat.add_le_add (by omega)
    apply (length_bitEncode_list_le (m := L) ?_).trans (Nat.mul_le_mul_right _ (by simpa using h))
    intro v hv
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self v).trans ((List.mem_range.mp hv).le.trans h)
  have ej := enum _ hn
  have es := enum _ hr
  simp only [plan, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at ej es ⊢
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-- **`OMPM|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopPrecedenceMakespan_mem_NP :
    multipurposeOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cg := polyCanonical_list (polyCanonical_list cn)
  have dg := polyDecodable_list (polyDecodable_list dn)
  have ci := polyCanonical_prod cn (polyCanonical_list cn)
  have di := polyDecodable_prod dn (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (P := fun i : Shop => WellFormed i ∧
      MultipurposeOpenShopPrecedenceMakespanFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cg (polyCanonical_prod cg
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))))
    (polyDecodable_prod dn (polyDecodable_prod dg (polyDecodable_prod dg
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))))
    (polyCanonical_prod ci (polyCanonical_prod ci (polyCanonical_prod cg cg)))
    (polyDecodable_prod di (polyDecodable_prod di (polyDecodable_prod dg dg)))
    ?_ poly_valid (fun _ _ => sound) budget ?_
  · intro x
    unfold multipurposeOpenShopPrecedenceMakespanDec
    cases bitDecode (α := Shop) x <;> simp
  · rintro i ⟨hw, t, a, hs⟩
    have hf := (fits_iff i t a).mpr hs
    exact ⟨_, complete hw hf, plan_bound hf (fun j s => (a j s).isLt)⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceMakespan
