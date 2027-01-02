/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCompleteResearchProgramDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP

The program itself can be exponentially large: every isolated problem must be in it. Instead,
list the problems **omitted** from the program, without repetition. Every omission needs a
witnessing pair, so the list that `complete` builds has at most two entries per pair. The length
of the list, compared with the number of all problems, suffices to check the budget.

A second list marks the HARD problems among the endpoints, including those classified by a
rule. Check that the marks are upward closed and that each omission follows from a marked
predecessor or an unmarked successor in the program. Upward closure rules out conflicting
classifications. The verifier also checks the strict order directly on the listed pairs.
Membership follows from the shared theorem for verifiers on decoded values
(`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate on decoded data -/

private abbrev Instance := MinimumCompleteResearchProgramInstance

/-- The omissions and the HARD marks. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The order can be checked by comparing pairs, without enumerating `Fin n`. -/
private def OrderCheck (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 ∧ ∀ q ∈ E, p.2 = q.1 → (p.1, q.2) ∈ E

private theorem orderCheck_iff (i : Instance) : OrderCheck i.1 i.2.1 ↔ WellFormed i := by
  constructor
  · intro h
    refine ⟨fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩, { irrefl := ?_, trans := ?_ }⟩
    · exact fun a ha => (h (a.val, a.val) ha).2.2.1 rfl
    · exact fun a b c hab hbc => (h (a.val, b.val) hab).2.2.2 (b.val, c.val) hbc rfl
  · rintro ⟨hr, ho⟩ ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := hr _ hp
    refine ⟨ha, hb, ?_, ?_⟩
    · intro he
      change a = b at he
      subst b
      exact ho.irrefl ⟨a, ha⟩ hp
    · rintro ⟨c, d⟩ hq he
      change b = c at he
      subst c
      exact ho.trans ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, (hr _ hq).2⟩ hp hq

/-- Every omitted problem is reached directly from a selected problem. -/
private def Covered (E : List (ℕ × ℕ)) (S H : List ℕ) : Prop :=
  ∀ y ∈ S, ∃ p ∈ E, (p.2 = y ∧ p.1 ∉ S ∧ p.1 ∈ H) ∨ (p.1 = y ∧ p.2 ∉ S ∧ p.2 ∉ H)

/-- The check of a certificate `(S, H)` for an instance `(n, E, B)`: the pairs in `E` name problems
below `n` and list a strict order, `S` lists distinct problems below `n`, at most `B` problems are
not in `S`, the marks `H` are upward closed along `E`, and `E` covers every omission in `S`. -/
private def Valid (i : Instance) (c : Certificate) : Prop :=
  OrderCheck i.1 i.2.1 ∧ c.1.Nodup ∧ (∀ a ∈ c.1, a < i.1) ∧ i.1 ≤ i.2.2 + c.1.length ∧
  (∀ p ∈ i.2.1, p.1 ∈ c.2 → p.2 ∈ c.2) ∧ Covered i.2.1 c.1 c.2

private instance instDecidableValid (i : Instance) (c : Certificate) : Decidable (Valid i c) := by
  unfold Valid OrderCheck Covered
  infer_instance

private theorem sound {i : Instance} {c : Certificate} (h : Valid i c) :
    WellFormed i ∧ MinimumCompleteResearchProgramFeasible i := by
  obtain ⟨S, H⟩ := c
  obtain ⟨ho, hs, hb, hk, hup, hcov⟩ := h
  have hw := (orderCheck_iff i).mp ho
  let O := S.toFinset.attachFin fun a ha => hb a (List.mem_toFinset.mp ha)
  have mem (x : Fin i.1) : x ∈ Oᶜ ↔ x.val ∉ S := by simp [O]
  refine ⟨hw, Oᶜ, ?_, fun x => decide (x.val ∈ H), fun y => ⟨?_, ?_⟩⟩
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_attachFin,
      List.toFinset_card_of_nodup hs]
    exact Nat.sub_le_iff_le_add.mpr hk
  · by_cases hy : y.val ∈ S
    · obtain ⟨⟨a, b⟩, he, ⟨rfl, ha, hH⟩ | ⟨rfl, hb', hH⟩⟩ := hcov _ hy
      · exact Or.inl ⟨⟨a, (hw.1 _ he).1⟩, (mem _).mpr ha, decide_eq_true hH, Or.inr he⟩
      · exact Or.inr ⟨⟨b, (hw.1 _ he).2⟩, (mem _).mpr hb', decide_eq_false hH, Or.inr he⟩
    · by_cases hH : y.val ∈ H
      · exact Or.inl ⟨y, (mem _).mpr hy, decide_eq_true hH, Or.inl rfl⟩
      · exact Or.inr ⟨y, (mem _).mpr hy, decide_eq_false hH, Or.inl rfl⟩
  · rintro ⟨⟨a, -, ha, hay⟩, ⟨b, -, hb', hyb⟩⟩
    have hA : a.val ∈ H := of_decide_eq_true ha
    have hY : y.val ∈ H := hay.elim (fun e => e ▸ hA) (fun he => hup (a.val, y.val) he hA)
    apply of_decide_eq_false hb'
    exact hyb.elim (fun e => e ▸ hY) (fun he => hup (y.val, b.val) he hY)

/-- A well-formed feasible instance with `n` problems has a valid certificate whose two lists have
at most two entries per pair each, all of them below `n`. -/
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : MinimumCompleteResearchProgramFeasible i) :
    ∃ c, Valid i c ∧ ∀ L ∈ [c.1, c.2], L.length ≤ 2 * i.2.1.length ∧ ∀ a ∈ L, a < i.1 := by
  classical
  obtain ⟨X, hX, f, h⟩ := hf
  let A := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have hA : A.length = 2 * i.2.1.length := by simp [A, two_mul]
  have ends (p : ℕ × ℕ) (hp : p ∈ i.2.1) : p.1 ∈ A ∧ p.2 ∈ A :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem hp),
      List.mem_append_right _ (List.mem_map_of_mem hp)⟩
  let S := Xᶜ.toList.map Fin.val
  have hS (x : Fin i.1) : x.val ∈ S ↔ x ∉ X := by simp [S, Fin.val_inj]
  have hB : ∀ a ∈ S, a < i.1 := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact x.isLt
  have hs : S.Nodup := (Finset.nodup_toList _).map Fin.val_injective
  have hk : i.1 ≤ i.2.2 + S.length := by
    have := Finset.card_add_card_compl X
    simp only [S, List.length_map, Finset.length_toList, Fintype.card_fin] at this ⊢
    omega
  let H := A.filter fun a => decide (∃ x : Fin i.1, x.val = a ∧ ForcedHard i X f x)
  have hH (x : Fin i.1) (hx : x.val ∈ A) : x.val ∈ H ↔ ForcedHard i X f x := by
    simp [H, hx, Fin.val_inj]
  have hcov : Covered i.2.1 S H := by
    intro a ha
    let y : Fin i.1 := ⟨a, hB a ha⟩
    have hy : y ∉ X := (hS y).mp ha
    rcases (h y).1 with ⟨x, hx, he, rfl | hxy⟩ | ⟨x, hx, he, rfl | hyx⟩
    · exact (hy hx).elim
    · exact ⟨(x.val, y.val), hxy, Or.inl ⟨rfl, mt (hS x).mp (not_not.mpr hx),
        (hH x (ends _ hxy).1).mpr ⟨x, hx, he, Or.inl rfl⟩⟩⟩
    · exact (hy hx).elim
    · exact ⟨(y.val, x.val), hyx, Or.inr ⟨rfl, mt (hS x).mp (not_not.mpr hx),
        fun hxH => (h x).2 ⟨(hH x (ends _ hyx).2).mp hxH, x, hx, he, Or.inl rfl⟩⟩⟩
  have hup : ∀ p ∈ i.2.1, p.1 ∈ H → p.2 ∈ H := by
    intro p hp hm
    let a : Fin i.1 := ⟨p.1, (hw.1 _ hp).1⟩
    let b : Fin i.1 := ⟨p.2, (hw.1 _ hp).2⟩
    apply (hH b (ends p hp).2).mpr
    obtain ⟨x, hx, hfx, hxa⟩ := (hH a (ends p hp).1).mp hm
    refine ⟨x, hx, hfx, Or.inr ?_⟩
    rcases hxa with rfl | hxa
    · exact hp
    · exact hw.2.trans x a b hxa hp
  refine ⟨(S, H), ⟨(orderCheck_iff _).mpr hw, hs, hB, hk, hup, hcov⟩, ?_⟩
  have sub : S ⊆ A := by
    intro a ha
    obtain ⟨p, hp, ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩⟩ := hcov a ha
    · exact (ends p hp).2
    · exact (ends p hp).1
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact ⟨(List.subperm_of_subset hs sub).length_le.trans_eq hA, hB⟩
  · refine ⟨(List.length_filter_le _ A).trans_eq hA, fun a ha => ?_⟩
    obtain ⟨x, rfl, -⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
    exact x.isLt

/-! ### Membership in NP -/

private theorem polyValid : PolyRaw fun z : Instance × Certificate => decide (Valid z.1 z.2) := by
  simp only [Valid, OrderCheck, Covered, ← List.dedup_eq_self, ← Nat.not_lt, ne_eq,
    ↓List.decide_forall_mem, ↓List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not,
    decide_implies, dite_eq_ite]
  fun_prop

/-- **MINIMUM COMPLETE RESEARCH PROGRAM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCompleteResearchProgram_mem_NP :
    minimumCompleteResearchProgramDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (α := Instance) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cl cl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ MinimumCompleteResearchProgramFeasible i) (fun x => ?_) polyValid
    (fun _ _ h => sound (of_decide_eq_true h)) (3 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [minimumCompleteResearchProgramDec, hx]
  · obtain ⟨⟨S, H⟩, hc, hL⟩ := complete h.1 h.2
    refine ⟨(S, H), decide_eq_true hc, ?_⟩
    have he := PolyRaw.length_le_encode_list i.2.1
    have bound (L : List ℕ) (h : L ∈ [S, H]) :
        (bitEncode L).length ≤ (bitEncode i).length * (bitEncode i).length := by
      obtain ⟨hl, hb⟩ := hL L h
      refine (list_nat_encode_length_le L i.1.size fun a ha =>
        Nat.size_le_size (hb a ha).le).trans (Nat.mul_le_mul ?_ ?_) <;>
      · simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
          BinaryNatEncoding.length_bitEncode]
        omega
    have hS := bound S (by simp)
    have hH := bound H (by simp)
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, pow_two]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumCompleteResearchProgram
