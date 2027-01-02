/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange

/-!
# Unit tasks with chain precedences: membership in NP

The certificate lists starting times in task order, followed by a list of `K` slots
covering all late tasks, padded with zeros if necessary. The starts are distinct, so
counting slots suffices. A schedule with idle time can be compressed by replacing each
start with the number of earlier starts. This preserves strict precedence and cannot
make an on-time task late. The resulting certificate uses at most `10 (|x| + 1)²` bits.

Increasing start times along every edge rule out loops. `Compatible` checks transitivity
on pairs of edges and requires two immediate edges to share a source exactly when they
share a target. An edge is immediate if no two-edge path joins the same endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Certificate := List ℕ × List ℕ
private abbrev Edge := ℕ × ℕ

private def Split (E : List Edge) (e : Edge) : Prop :=
  ∃ g ∈ E, g.1 = e.1 ∧ (g.2, e.2) ∈ E

private def Compatible (E : List Edge) (e f : Edge) : Prop :=
  (e.2 = f.1 → (e.1, f.2) ∈ E) ∧
  (¬ Split E e → ¬ Split E f → (e.1 = f.1 ↔ e.2 = f.2))

private def Accept (i : TardyTasksUnitChainsInstance) (s l : List ℕ) : Prop :=
  0 < i.2.2 ∧ i.2.2 ≤ i.1.length ∧ l.length = i.2.2 ∧ s.Nodup ∧
  s.length = i.1.length ∧
  (∀ p ∈ s.zip i.1, 0 < p.2 ∧ (p.1 < p.2 ∨ p.1 ∈ l)) ∧
  (∀ e ∈ i.2.1, e.1 < s.length ∧ e.2 < s.length ∧ s.getD e.1 0 < s.getD e.2 0) ∧
  ∀ e ∈ i.2.1, ∀ f ∈ i.2.1, Compatible i.2.1 e f

private theorem immediate_iff {i : TardyTasksUnitChainsInstance}
    (hb : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length)
    {a b : Task i} (h : Prec i a b) :
    ImmediatePredecessor i a b ↔ ¬ Split i.2.1 (a.val, b.val) := by
  constructor
  · rintro ⟨_, hi⟩ ⟨⟨x, y⟩, he, rfl, hy⟩
    exact hi ⟨y, (hb _ he).2⟩ ⟨he, hy⟩
  · exact fun hn => ⟨h, fun c hc => hn ⟨(a.val, c.val), hc.1, rfl, hc.2⟩⟩

private theorem compress {i : TardyTasksUnitChainsInstance} (h : TardyTasksUnitChainsFeasible i) :
    ∃ σ : Task i → ℕ, Function.Injective σ ∧ (∀ t, σ t < i.1.length) ∧
      (∀ a b, Prec i a b → σ a < σ b) ∧
      (Finset.univ.filter fun t => deadline i t < σ t + 1).card ≤ i.2.2 := by
  obtain ⟨τ, ⟨hinj, _⟩, hp, hl⟩ := h
  let before (a : Task i) := Finset.univ.filter fun b => τ b < τ a
  have hlt {a b} (hab : τ a < τ b) : (before a).card < (before b).card := by
    apply Finset.card_lt_card
    refine ⟨fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans (Finset.mem_filter.mp hc).2 hab⟩, fun hsub => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, hab⟩))).2
  refine ⟨fun a => (before a).card, ?_, ?_, fun a b hab => hlt (hp a b hab), ?_⟩
  · intro a b he
    apply hinj
    exact le_antisymm (le_of_not_gt fun h => (hlt h).ne he.symm)
      (le_of_not_gt fun h => (hlt h).ne he)
  · intro a
    have hs : before a ⊂ Finset.univ := ⟨Finset.subset_univ _, fun h =>
      lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ a))).2⟩
    simpa [Task] using Finset.card_lt_card hs
  · refine le_trans (Finset.card_le_card ?_) hl
    intro a ha
    have hle : (before a).card ≤ τ a := by
      rw [← Finset.card_range (τ a)]
      exact Finset.card_le_card_of_injOn τ
        (fun _ hb => Finset.mem_range.mpr (Finset.mem_filter.mp hb).2) hinj.injOn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (Nat.succ_le_succ hle)⟩

private theorem sound {i : TardyTasksUnitChainsInstance} {s l : List ℕ}
    (h : Accept i s l) : WellFormed i ∧ TardyTasksUnitChainsFeasible i := by
  obtain ⟨hk, hkn, hl, hn, hs, hz, he, hc⟩ := h
  let σ (a : Task i) := s.getD a.val 0
  have hb : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length := by
    rw [← hs]
    exact fun e h => ⟨(he e h).1, (he e h).2.1⟩
  have hp : ∀ a b, Prec i a b → σ a < σ b := fun a b hab =>
    (he (a.val, b.val) hab).2.2
  have hi : Function.Injective σ := by
    intro a b hab
    have ha : a.val < s.length := hs.symm ▸ a.isLt
    have hb' : b.val < s.length := hs.symm ▸ b.isLt
    unfold σ at hab
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb'] at hab
    have heq := List.nodup_iff_injective_getElem.mp hn
      (a₁ := ⟨a.val, ha⟩) (a₂ := ⟨b.val, hb'⟩) hab
    exact Fin.ext (congrArg (fun t : Fin s.length => t.val) heq)
  have hz' (a : Task i) : 0 < deadline i a ∧ (σ a < deadline i a ∨ σ a ∈ l) := by
    have ha : a.val < (s.zip i.1).length := by simp [hs, a.isLt]
    have hh := hz _ (List.getElem_mem ha)
    rw [List.getElem_zip] at hh
    simpa only [σ, List.getD_eq_getElem s 0 (show a.val < s.length by rw [hs]; exact a.isLt),
      deadline, List.get_eq_getElem] using hh
  refine ⟨⟨?_, hk, hkn, hb, ?_, ?_, ?_⟩, σ, ⟨hi, fun _ _ h => h⟩, hp, ?_⟩
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    exact (hz' ⟨j, hj⟩).1
  · exact { irrefl := fun a ha => lt_irrefl _ (hp a a ha)
            trans := fun a b c hab hbc =>
              (hc (a.val, b.val) hab (b.val, c.val) hbc).1 rfl }
  · intro t a b ha hb'
    exact Fin.ext (((hc (a.val, t.val) ha.1 (b.val, t.val) hb'.1).2
      ((immediate_iff hb ha.1).mp ha) ((immediate_iff hb hb'.1).mp hb')).mpr rfl)
  · intro t a b ha hb'
    exact Fin.ext (((hc (t.val, a.val) ha.1 (t.val, b.val) hb'.1).2
      ((immediate_iff hb ha.1).mp ha) ((immediate_iff hb hb'.1).mp hb')).mp rfl)
  · refine le_trans (Finset.card_le_card_of_injOn σ ?_ hi.injOn)
      ((List.toFinset_card_le l).trans hl.le)
    intro a ha
    have ht := (Finset.mem_filter.mp ha).2
    exact List.mem_toFinset.mpr ((hz' a).2.resolve_left (by omega))

private theorem complete {x : List Bool} {i : TardyTasksUnitChainsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TardyTasksUnitChainsFeasible i) :
    ∃ s l : List ℕ, (bitEncode (s, l)).length ≤ 10 * (x.length + 1) ^ 2 ∧ Accept i s l := by
  obtain ⟨hd, hk, hkn, hb, ho, hpred, hsucc⟩ := hw
  obtain ⟨σ, hi, hσ, hp, hlate⟩ := compress hf
  let late := Finset.univ.filter fun t => deadline i t < σ t + 1
  let l := late.toList.map σ ++ List.replicate (i.2.2 - late.card) 0
  have hl : l.length = i.2.2 := by simp [l, Nat.add_sub_of_le (show late.card ≤ _ from hlate)]
  refine ⟨List.ofFn σ, l, ?_, hk, hkn, hl, List.nodup_ofFn.mpr hi, List.length_ofFn, ?_, ?_, ?_⟩
  · have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
    have h₁ := bounded_nat_list_encode_length_le (List.ofFn σ) i.1.length (by simp)
      (by simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hσ)
    have h₂ := bounded_nat_list_encode_length_le l i.1.length (hl.le.trans hkn) (by
      intro t ht
      rcases List.mem_append.mp ht with ha | ha
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
        exact hσ a
      · rw [(List.mem_replicate.mp ha).2]
        exact hk.trans_le hkn)
    change (delimit (bitEncode (List.ofFn σ)) ++ bitEncode l).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith
  · intro p h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zip, List.getElem_ofFn]
    have hj' : j < i.1.length := by simpa using hj
    refine ⟨hd _ (List.getElem_mem hj'), ?_⟩
    by_cases ht : σ ⟨j, hj'⟩ < i.1[j]
    · exact Or.inl ht
    · exact Or.inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨⟨j, hj'⟩,
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Nat.lt_succ_of_le (le_of_not_gt ht)⟩), rfl⟩)))
  · rintro ⟨a, b⟩ he
    obtain ⟨ha, hb'⟩ := hb _ he
    simp only [List.length_ofFn]
    refine ⟨ha, hb', ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using ha),
      List.getD_eq_getElem _ _ (by simpa using hb'), List.getElem_ofFn, List.getElem_ofFn]
    exact hp ⟨a, ha⟩ ⟨b, hb'⟩ he
  · rintro ⟨a, b⟩ he ⟨c, d⟩ hf
    have hab : Prec i ⟨a, (hb _ he).1⟩ ⟨b, (hb _ he).2⟩ := he
    have hcd : Prec i ⟨c, (hb _ hf).1⟩ ⟨d, (hb _ hf).2⟩ := hf
    constructor
    · rintro (rfl : b = c)
      exact ho.trans _ _ _ hab hcd
    · intro h₁ h₂
      have ha := (immediate_iff hb hab).mpr h₁
      have hc := (immediate_iff hb hcd).mpr h₂
      constructor
      · rintro (rfl : a = c)
        exact congrArg Fin.val (hsucc _ _ _ ha hc)
      · rintro (rfl : b = d)
        exact congrArg Fin.val (hpred _ _ _ ha hc)

private instance instDecidableCompatible (E : List Edge) (e f : Edge) :
    Decidable (Compatible E e f) := by
  unfold Compatible Split
  infer_instance

private instance instDecidableAccept (i : TardyTasksUnitChainsInstance) (s l : List ℕ) :
    Decidable (Accept i s l) := by
  unfold Accept
  infer_instance

private def verify (z : TardyTasksUnitChainsInstance × Certificate) : Bool :=
  decide (Accept z.1 z.2.1 z.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [Accept, ← List.dedup_eq_self, Bool.decide_and, Bool.decide_or, List.decide_forall_mem]
  simp only [Compatible, Split, imp_iff_not_or, not_not, Bool.decide_and, Bool.decide_or,
    Bool.decide_iff_dist, beq_eq_decide, decide_not, List.decide_exists_mem]
  fun_prop

/-- **SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP for unit lengths and chains.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem tardyTasksUnitChains_mem_NP :
    tardyTasksUnitChainsDec ∈ Cslib.Complexity.NP := by
  have cNat := polyCanonical_nat
  have dNat := polyDecodable_nat
  have cList := polyCanonical_list cNat
  have dList := polyDecodable_list dNat
  have cEdges := polyCanonical_list (polyCanonical_prod cNat cNat)
  have dEdges := polyDecodable_list (polyDecodable_prod dNat dNat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TardyTasksUnitChainsFeasible i)
    (polyCanonical_prod cList (polyCanonical_prod cEdges cNat))
    (polyDecodable_prod dList (polyDecodable_prod dEdges dNat))
    (polyCanonical_prod cList cList) (polyDecodable_prod dList dList) ?_ polyVerify ?_
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := TardyTasksUnitChainsInstance) x <;>
      simp [tardyTasksUnitChainsDec, hx]
  · intro i c h
    exact sound (s := c.1) (l := c.2) (of_decide_eq_true h)
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, l, hlen, h⟩ := complete (bitDecode_bitEncode i) hw hf
    exact ⟨(s, l), decide_eq_true h, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
