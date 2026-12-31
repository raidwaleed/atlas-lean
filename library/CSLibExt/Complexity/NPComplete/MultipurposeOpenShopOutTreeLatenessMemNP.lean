/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# NP membership for unit-time multipurpose open shops with out-tree precedence

Each row gives the job, stage, start time and machine of an operation. The verifier ranges
over the job and stage indices of the instance to check well-formedness and coverage. It
checks lateness by comparing `start + d⁻ + K⁻ < d⁺ + K⁺` for each unit operation. On a
well-formed instance, an open-shop schedule respecting precedence and the lateness bound
gives a witness with one row per job-stage pair. The positive parts of the due date and
bound suffice to bound the bit length of each start time in this witness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open MultipurposeFlowShopPrecedenceMakespan
  (Prec completionTime StagesWellFormed PrecedenceWellFormed)
open MultipurposeFlowShopOutTreeLateness
  (MultipurposeFlowShopOutTreeLatenessInstance Job Stage ImmediatePredecessor WellFormed
    dueDate bound)

/-! ### Checks on decoded data -/

private abbrev Inst := MultipurposeFlowShopOutTreeLatenessInstance
private abbrev Pair := ℕ × ℕ
-- (job, stage), (start, machine)
private abbrev Row := Pair × Pair
private abbrev Cert := List Row

private def Covers (i : Inst) (c : Cert) : Prop :=
  ∀ j : Job i, ∀ s : Stage i, ∃ e ∈ c, e.1.1 = j ∧ e.1.2 = s

private def Local (i : Inst) (e : Row) : Prop :=
  e.2.2 ∈ i.2.1.getD e.1.2 [] ∧
    e.2.1 + (i.2.2.1.getD e.1.1 (0, 0)).2 + i.2.2.2.2.2 <
      (i.2.2.1.getD e.1.1 (0, 0)).1 + i.2.2.2.2.1

private def Compatible (i : Inst) (e f : Row) : Prop :=
  (e.2.1 = f.2.1 → (e.1.1 = f.1.1 → e.1.2 = f.1.2) ∧
    (e.2.2 = f.2.2 → e.1.1 = f.1.1 ∧ e.1.2 = f.1.2)) ∧
    ((e.1.1, f.1.1) ∈ i.2.2.2.1 → e.2.1 < f.2.1)

private def Check (i : Inst) (c : Cert) : Prop :=
  WellFormed i ∧ Covers i c ∧ (∀ e ∈ c, Local i e) ∧ ∀ e ∈ c, ∀ f ∈ c, Compatible i e f

open Classical in
private theorem check_poly : PolyRaw (fun z : Inst × Cert => decide (Check z.1 z.2)) := by
  have distinct (μ : List (List ℕ)) : (μ.map List.toFinset).Nodup ↔
      ∀ s t : Fin μ.length, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s.val = t.val := by
    simp only [List.getD_eq_get]
    simp [List.nodup_iff_injective_getElem, Function.Injective, Fin.forall_iff, Fin.ext_iff]
  have strict (n : ℕ) (r : Fin n → Fin n → Prop) : IsStrictOrder (Fin n) r ↔
      (∀ j, ¬ r j j) ∧ ∀ j k l, r j k → r k l → r j l :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  have indices (n : ℕ) (p : ℕ → Prop) : (∀ j < n, p j) ↔ ∀ j ∈ List.range n, p j := by simp
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [Check, Covers, Local, Compatible, WellFormed, StagesWellFormed, PrecedenceWellFormed,
    strict, ImmediatePredecessor, Prec, distinct, Fin.ext_iff, Fin.forall_iff, indices,
    Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset, ne_eq,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, imp]
  fun_prop

/-! ### Soundness of the operation checks -/

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  simp [Nat.Ico_succ_singleton]

private theorem sound {i : Inst} {c : Cert} (hc : Check i c) :
    WellFormed i ∧ MultipurposeOpenShopOutTreeLatenessFeasible i := by
  obtain ⟨hw, cover, loc, pairs⟩ := hc
  -- Extra or repeated rows are harmless: all constraints hold on the selected rows.
  choose e he hj hs using cover
  have row (j : Job i) (s : Stage i) := loc _ (he j s)
  simp only [Local, hj, hs, List.getD_eq_get] at row
  let σ (j : Job i) (s : Stage i) := (e j s).2.1
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨(e j s).2.2, hw.1.2.1 _ (List.get_mem _ _) _ (row j s).1⟩
  have together (j k : Job i) (s t : Stage i) := pairs _ (he j s) _ (he k t)
  simp only [Compatible, hj, hs] at together
  refine ⟨hw, σ, a, ⟨⟨fun j s => (row j s).1, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s t hst
    rw [unit_disjoint]
    exact fun h => hst (Fin.ext (((together j j s t).1 h).1 rfl))
  · intro j s k t hne hm
    rw [unit_disjoint]
    intro h
    obtain ⟨h₁, h₂⟩ := ((together j k s t).1 h).2 (congrArg Fin.val hm)
    exact hne (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · intro j k h t
    exact Finset.sup_le fun s _ => (together j k s t).2 h
  · intro j
    have aux (s : Stage i) : σ j s + 1 ≤ (dueDate i j + bound i).toNat := by
      have := (row j s).2
      unfold σ dueDate bound
      omega
    have hle : completionTime (fun _ _ => 1) σ j ≤ (dueDate i j + bound i).toNat :=
      Finset.sup_le fun s _ => aux s
    have hs₀ := aux ⟨0, List.length_pos_iff.mpr hw.1.1⟩
    omega

/-! ### A certificate from a feasible schedule -/

private def entry (i : Inst) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (q : Job i × Stage i) : Row :=
  ((q.1, q.2), (σ q.1 q.2, a q.1 q.2))

private noncomputable def certificate (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin i.1) : Cert :=
  Finset.univ.toList.map (entry i σ a)

private theorem complete {i : Inst} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (hs : MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopPrecedenceSchedule
      i.1 i.2.1 i.2.2.2.1 σ a)
    (hl : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i) :
    Check i (certificate i σ a) := by
  have le (j : Job i) (s : Stage i) : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
    Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro j s
    exact ⟨entry i σ a (j, s), List.mem_map_of_mem (by simp), rfl, rfl⟩
  · intro e he
    obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [Local, entry, List.getD_eq_get]
    have h := hl j
    unfold dueDate bound at h
    have := le j s
    exact ⟨hs.1.1 j s, by omega⟩
  · intro e he f hf
    obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨k, t⟩, _, rfl⟩ := List.mem_map.mp hf
    simp only [Compatible, entry]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => (le j s).trans (hs.2 j k h t)⟩
    · intro hj
      have ej := Fin.ext hj
      subst k
      by_contra hn
      exact (unit_disjoint _ _).mp (hs.1.2.1 j s t (fun h => hn (congrArg Fin.val h))) h
    · intro hm
      by_contra hn
      have ne : (j, s) ≠ (k, t) := by
        rintro h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact hn ⟨rfl, rfl⟩
      exact (unit_disjoint _ _).mp (hs.1.2.2 j s k t ne (Fin.ext hm)) h

private theorem certificate_length {i : Inst} {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (hc : Check i (certificate i σ a)) :
    (bitEncode (certificate i σ a)).length ≤
      (bitEncode i).length ^ 2 * (18 * (bitEncode i).length + 9) := by
  generalize hn : (bitEncode i).length = n
  have hj := PolyRaw.length_le_encode_list i.2.2.1
  have hs := PolyRaw.length_le_encode_list i.2.1
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hn
  have hcount : (certificate i σ a).length ≤ n ^ 2 := by
    simp only [certificate, List.length_map, Finset.length_toList, Finset.card_univ,
      Fintype.card_prod, Job, Stage, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  -- Pair framing counts the four field lengths with weights 4, 2, 2, 1 and adds four bits.
  refine (PolyRaw.length_encode_list_le _ (9 * n + 4) ?_).trans
    ((Nat.mul_le_mul_right _ hcount).trans_eq (by ring))
  intro e he
  have hl := (hc.2.2.1 e he).2
  obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp he
  simp only [entry, List.getD_eq_get] at hl
  have ht := Nat.size_le_size (show σ j s ≤ (i.2.2.1.get j).1 + i.2.2.2.2.1 by omega)
  have hd := PolyRaw.length_encode_mem_le (List.get_mem i.2.2.1 j)
  have hadd := PolyRaw.length_encode_add_le (i.2.2.1.get j).1 i.2.2.2.2.1
  have ha := Nat.size_le_size (a j s).isLt.le
  have h₁ := (size_le_self _).trans j.isLt.le
  have h₂ := (size_le_self _).trans s.isLt.le
  simp only [entry, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hd hadd ⊢
  omega

/-! ### Verification on arbitrary bitstrings -/

/-- **`OMPM|outtree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopOutTreeLateness_mem_NP :
    multipurposeOpenShopOutTreeLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have ci : PolyCanonical Inst := polyCanonical_prod cn
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn))
      (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod (polyCanonical_list cp) cp)))
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hi : PolyDecodable Inst := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn))
      (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod (polyDecodable_list hp) hp)))
  refine mem_NP_of_polyRaw ci hi (polyCanonical_list (polyCanonical_prod cp cp))
    (polyDecodable_list (polyDecodable_prod hp hp))
    (P := fun i => WellFormed i ∧ MultipurposeOpenShopOutTreeLatenessFeasible i)
    (fun x => ?_) check_poly (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X ^ 2 * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9)) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [multipurposeOpenShopOutTreeLatenessDec, hx]
  · rintro i ⟨hw, σ, a, hs, hl⟩
    have hcheck := complete hw hs hl
    exact ⟨certificate i σ a, decide_eq_true hcheck, by simpa using certificate_length hcheck⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
