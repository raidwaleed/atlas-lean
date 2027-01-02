/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelaysDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanNPComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS

The theorem `satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays` composes a
reduction from SAT to `1|prec(l); pᵢ = 1|C_max` with a reduction that gives every task the
common lag `l` as its delay and keeps the precedence pairs. The delay bound is `l + 1`, which is
positive. The makespan bound is kept when there is a job, and is `1` when there is none.

A time lag instance must have unit processing times and a transitive precedence relation, which
sequencing with delays does not ask for. The reduction tests both conditions and sends an
instance failing one of them to a malformed instance. The other conditions on a time lag
instance follow from those on its image and from the existence of a schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PrecedenceTimeLagMakespan (PrecedenceTimeLagMakespanInstance precedenceTimeLagMakespanDec
  PrecedenceTimeLagMakespanFeasible precedenceTimeLagMakespan_npComplete)

-- The processing times are all `1`, and the listed pairs are closed under composition.
private def unitClosed (i : PrecedenceTimeLagMakespanInstance) : Bool :=
  i.1.all (fun p => decide (p = 1)) &&
    i.2.1.all fun e => i.2.1.all fun f => !decide (e.2 = f.1) || decide ((e.1, f.2) ∈ i.2.1)

private theorem unitClosed_iff (i : PrecedenceTimeLagMakespanInstance) :
    unitClosed i = true ↔ (∀ p ∈ i.1, p = 1) ∧
      ∀ e ∈ i.2.1, ∀ f ∈ i.2.1, e.2 = f.1 → (e.1, f.2) ∈ i.2.1 := by
  simp only [unitClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, imp_iff_not_or]

-- Bounds zero make an instance malformed.
private def malformed : PrecedenceConstrainedSequencingWithDelaysInstance := ([], [], 0, 0)

private def withDelays (i : PrecedenceTimeLagMakespanInstance) :
    PrecedenceConstrainedSequencingWithDelaysInstance :=
  (i.1.map fun _ => i.2.2.1, i.2.1, i.2.2.1 + 1, if i.1 = [] then 1 else i.2.2.2)

private def target (i : PrecedenceTimeLagMakespanInstance) :
    PrecedenceConstrainedSequencingWithDelaysInstance :=
  if unitClosed i = true then withDelays i else malformed

private theorem polyTarget : PolyRaw target := by
  unfold target unitClosed withDelays
  fun_prop

private theorem not_wellFormed_malformed : ¬ WellFormed malformed := fun h =>
  Nat.lt_irrefl 0 h.2.2.1

private theorem wellFormed_feasible_iff {i : PrecedenceTimeLagMakespanInstance}
    (hu : unitClosed i = true) :
    (PrecedenceTimeLagMakespan.WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i) ↔
      WellFormed (withDelays i) ∧
        PrecedenceConstrainedSequencingWithDelaysFeasible (withDelays i) := by
  obtain ⟨hone, htrans⟩ := (unitClosed_iff i).mp hu
  have hlen : (withDelays i).1.length = i.1.length := List.length_map _
  have hdelay (t : Task (withDelays i)) : delay (withDelays i) t = i.2.2.1 := by
    obtain ⟨_, _, h⟩ := List.mem_map.mp (List.get_mem (withDelays i).1 t)
    exact h.symm
  constructor
  · rintro ⟨⟨-, hb, -⟩, σ, ⟨hinj, hsep⟩, hlag, hend⟩
    let τ : Task (withDelays i) → ℕ := fun t => σ (t.cast hlen)
    have hτ (t t') (h : Edge (withDelays i) t t') : τ t + delay (withDelays i) t < τ t' := by
      have : σ (t.cast hlen) + 1 + i.2.2.1 ≤ σ (t'.cast hlen) := hlag _ _ h
      rw [hdelay]
      change σ (t.cast hlen) + i.2.2.1 < σ (t'.cast hlen)
      omega
    refine ⟨⟨fun e he => by rw [hlen]; exact hb e he, fun t ht => ?_, Nat.succ_pos _, ?_, ?_⟩,
      τ, ⟨hinj.comp (Fin.cast_injective hlen), fun t t' => hsep _ _⟩, hτ, fun t => ?_⟩
    · have h := ht.lift (p := (· < ·)) τ fun a b hab => (Nat.le_add_right _ _).trans_lt (hτ a b hab)
      rw [Relation.transGen_eq_self] at h
      exact Nat.lt_irrefl _ h
    · intro d hd
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
      exact Nat.le_succ _
    · change 0 < if i.1 = [] then 1 else i.2.2.2
      split
      · exact Nat.one_pos
      · next h =>
        exact (Nat.succ_pos _).trans_le (hend ⟨0, List.length_pos_iff.mpr h⟩)
    · have h : i.1 ≠ [] := List.length_pos_iff.mp ((Nat.zero_le _).trans_lt (t.cast hlen).isLt)
      change _ ≤ if i.1 = [] then 1 else i.2.2.2
      rw [ite_eq_right h]
      exact hend _
  · rintro ⟨⟨hb, -⟩, σ, ⟨hinj, hsep⟩, hlag, hend⟩
    let τ : PrecedenceTimeLagMakespan.Job i → ℕ := fun t => σ (t.cast hlen.symm)
    have hτ (t t') (h : PrecedenceTimeLagMakespan.Prec i t t') : τ t + 1 + i.2.2.1 ≤ τ t' := by
      have := hlag (t.cast hlen.symm) (t'.cast hlen.symm) h
      rw [hdelay] at this
      change σ (t.cast hlen.symm) + 1 + i.2.2.1 ≤ σ (t'.cast hlen.symm)
      omega
    refine ⟨⟨hone, fun e he => by rw [← hlen]; exact hb e he,
      { irrefl := fun t ht => ?_, trans := fun a b c hab hbc => htrans _ hab _ hbc rfl }⟩,
      τ, ⟨hinj.comp (Fin.cast_injective hlen.symm), fun t t' => hsep _ _⟩, hτ, fun t => ?_⟩
    · have := hτ t t ht
      omega
    · have h : i.1 ≠ [] := List.length_pos_iff.mp ((Nat.zero_le _).trans_lt t.isLt)
      have ht : τ t + 1 ≤ if i.1 = [] then 1 else i.2.2.2 := hend _
      rwa [ite_eq_right h] at ht

private theorem target_correct (i : PrecedenceTimeLagMakespanInstance) :
    (PrecedenceTimeLagMakespan.WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i) ↔
      WellFormed (target i) ∧ PrecedenceConstrainedSequencingWithDelaysFeasible (target i) := by
  unfold target
  split
  · next h => exact wellFormed_feasible_iff h
  · next h =>
    refine iff_of_false (fun hi => h ((unitClosed_iff i).mpr ⟨hi.1.1, ?_⟩))
      fun hi => not_wellFormed_malformed hi.1
    intro e he f hf hef
    have hb := hi.1.2.1
    have hf' : (e.2, f.2) ∈ i.2.1 := by rw [hef]; exact hf
    exact hi.1.2.2.trans ⟨e.1, (hb e he).1⟩ ⟨e.2, (hb e he).2⟩ ⟨f.2, (hb f hf).2⟩ he hf'

private theorem precedenceTimeLagMakespanDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed
      precedenceTimeLagMakespanDec precedenceConstrainedSequencingWithDelaysDec := by
  have cl := polyCanonical_list polyCanonical_nat
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have h := PolyRaw.decodeElim
    (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cp) cp))
    (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list dp) dp)) polyTarget malformed
  refine ⟨_, h.comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceTimeLagMakespanInstance) x with
  | none => simp [precedenceTimeLagMakespanDec, precedenceConstrainedSequencingWithDelaysDec, hx,
      not_wellFormed_malformed]
  | some i => simp [precedenceTimeLagMakespanDec, precedenceConstrainedSequencingWithDelaysDec, hx,
      target_correct]

/-- **SAT reduces to PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM PRECEDENCE CONSTRAINED
SEQUENCING WITH DELAYS; Bernstein, Rodeh and Gertner (1989); Leung, Vornberger and Witthoff (1984)
for equal delays. -/
public theorem satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceConstrainedSequencingWithDelaysDec := by
  obtain ⟨f, hf, ef⟩ := precedenceTimeLagMakespan_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨g, hg, eg⟩ := precedenceTimeLagMakespanDec_polyManyOneRed
  exact ⟨g ∘ f, hf.comp hg, fun x => (ef x).trans (eg (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays
