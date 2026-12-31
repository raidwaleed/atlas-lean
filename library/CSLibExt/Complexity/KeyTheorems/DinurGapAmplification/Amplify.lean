/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Composing preprocessing with powering

Preprocessing loses a factor `loss S` in the gap, so choose twice that factor as the requested
powering gain. The input alphabet need not have exactly three letters. On empty lists use the
identity. With a nonempty list and an invalid endpoint or an empty alphabet there cannot be a
satisfying assignment, and a single variable with an empty alphabet suffices.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud

open Cslib.Complexity.PolynomialEncoding

private def valid (I : CSPInstance) := decide (0 < I.2.1) &&
  I.2.2.all fun r => decide (r.1 < I.1 ∧ r.2.1 < I.1)

private noncomputable def amplify (S : Seed) (A : CSPInstance → CSPInstance)
    (I : CSPInstance) : CSPInstance :=
  if I.2.2 = [] then I else if valid I then A (prep S I) else (1, 0, [])

private theorem raw_amplify (S : Seed) {A : CSPInstance → CSPInstance} (ha : PolyRaw A) :
    PolyRaw (amplify S A) := by
  have hv : PolyRaw valid := by unfold valid; fun_prop
  exact PolyRaw.ite_comp (by fun_prop) PolyRaw.id (PolyRaw.ite hv ((poly_prep S).comp ha)
    (PolyRaw.const _))

private theorem valid_of_sat (I : CSPInstance) (hm : I.2.2 ≠ []) (h : ∃ a, cspVal I a = 1) :
    valid I = true := by
  classical
  obtain ⟨a, ha⟩ := h
  have hp : (I.2.2.length : ℚ) ≠ 0 := by simpa using hm
  rw [cspVal, ite_eq_right hm, div_eq_iff hp, one_mul, Nat.cast_inj,
    List.length_filter_eq_length_iff] at ha
  rw [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hm
    obtain ⟨hu, _⟩ := of_decide_eq_true (ha r hr)
    exact Nat.zero_lt_of_lt (a ⟨_, hu⟩).isLt
  intro r hr
  obtain ⟨hu, hv, _⟩ := of_decide_eq_true (ha r hr)
  exact decide_eq_true ⟨hu, hv⟩

private theorem choose_power (S : Seed) :
    ∃ (e D : ℕ) (α : ℚ) (A : CSPInstance → CSPInstance),
      2 ≤ e ∧ 1 ≤ D ∧ 0 < α ∧ α < 1 ∧ PolyRaw A ∧
      ∀ I, I.2.1 ≤ 3 → 0 < I.2.1 → Amplifies (2 * (loss S : ℚ)) α D D e
        (prep S I) (A (prep S I)) := by
  have hl : 0 < lamBound S := by unfold lamBound; positivity
  have hh : lamBound S < arity S := by rw [lamBound, arity_eq]; push_cast; linarith
  have hg : (1 : ℚ) ≤ 2 * loss S := by
    have : (1 : ℚ) ≤ loss S := by exact_mod_cast loss_pos S
    linarith
  obtain ⟨e, D, α, A, he, hD, hα, hu, hp, ha⟩ :=
    Regular.regular_amplification (arity S) _ hl hh _ hg
  refine ⟨e, D, α, A, he, hD, hα, hu, hp, ?_⟩
  intro I hq hn
  exact ha _ _ _ (system S I hq) (global_length S I).2.2 hn hq (as_lists S I hq) loop
    (spectral S I)

-- Choose the powering gain to offset preprocessing and double the gap up to the cap.
public theorem amplifier_exists :
    ∃ (e : ℕ) (c α : ℚ) (d D V : ℕ) (T : CSPInstance → CSPInstance),
      2 ≤ e ∧ PolyRaw T ∧ gapAmplification 3 c α d D e V T := by
  obtain ⟨S⟩ := seed_exists
  obtain ⟨e, D, α, A, he, hD, hα, hα', hp, ha⟩ := choose_power S
  let d := D * (overhead S * arity S)
  let B := D * (2 * arity S + 1)
  have hV : 1 ≤ overhead S := by
    have := S.base_ge
    change 0 < overhead S
    unfold overhead; positivity
  have hd : 1 ≤ d := by
    change 0 < d
    unfold d; rw [arity_eq]; positivity
  have hB : 1 ≤ B := Nat.mul_pos hD (Nat.succ_pos _)
  refine ⟨e, 2, α, d, B, overhead S, amplify S A, he, raw_amplify S hp, by decide,
    by norm_num, hα, hα', hd, hB, hV, ?_⟩
  intro I hq
  by_cases hm : I.2.2 = []
  · rw [show amplify S A I = I by simp [amplify, hm]]
    refine ⟨?_, Nat.le_self_pow (by omega) _, id, Nat.le_mul_of_pos_left _ hd,
      fun v => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hB), id, ?_⟩
    · exact le_trans (by omega : I.1 ≤ I.2.2.length + I.1 + 1) (Nat.le_mul_of_pos_left _ hV)
    intro δ hδ _ hg a
    have := hg a
    rw [cspVal, ite_eq_left hm] at this
    linarith
  by_cases hv : valid I
  · rw [show amplify S A I = A (prep S I) by simp [amplify, hm, hv]]
    rw [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    obtain ⟨hn, hsz, hw, hlen, hdeg, hs, hg⟩ := ha I hq hv.1
    have hm' := List.length_pos_iff.mpr hm
    have hnet := network_bound S hm'
    refine ⟨?_, hsz, fun h => hw (well_formed S I hq h), ?_, ?_,
      fun h => hs (complete S I hq hv.1 h), ?_⟩
    · rw [hn]
      exact hnet.trans (Nat.mul_le_mul_left _ (by omega))
    · apply hlen.trans
      change D * (tests S I).length ≤ D * (overhead S * arity S) * I.2.2.length
      rw [test_count, Nat.mul_assoc D (overhead S * arity S)]
      exact Nat.mul_le_mul_left D ((Nat.mul_le_mul_right _ hnet).trans_eq
        (by rw [Nat.mul_right_comm]))
    · intro v
      exact (hdeg v).trans ((Nat.mul_le_mul_left D (Nat.add_le_add_right
        (degree_bound S I hq v) 1)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    intro δ hδ hu h
    have hl : (1 : ℚ) ≤ loss S := by exact_mod_cast loss_pos S
    have hh : 0 < (loss S : ℚ) := zero_lt_one.trans_le hl
    have hb : δ / loss S ≤ 1 := (div_le_one hh).mpr (hu.trans hl)
    have h' := hg _ (div_pos hδ hh) hb (sound S I hq hv.1
      (fun r hr => of_decide_eq_true (hv.2 r hr)) hm' hδ h)
    rwa [show 2 * (loss S : ℚ) * (δ / loss S) = 2 * δ by field_simp] at h'
  rw [show amplify S A I = (1, 0, []) by simp [amplify, hm, hv]]
  refine ⟨Nat.mul_pos hV (Nat.succ_pos _), Nat.zero_le _, fun _ => by simp [CSPWellFormed],
    Nat.zero_le _, fun _ => Nat.zero_le _, fun h => (hv (valid_of_sat I hm h)).elim, ?_⟩
  intro _ _ _ _ a
  exact Fin.elim0 (a ⟨0, Nat.zero_lt_one⟩)

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Cloud
