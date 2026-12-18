/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BlumCompression
import Mathlib.Data.Finset.Max

/-!
# Tests for `Cslib.BlumCompressionWanted.blum_compression`
-/

namespace CSLibExtTest.Computability.Decidability.BlumCompression

open Cslib.Decidability Cslib.BlumCompressionWanted
open Nat.Partrec (Code)

/-- Positive nonzero test: for any Blum measure `Φ` and the nonzero computable bound
`g n = n * n + 1`, `blum_compression` produces a total partial recursive function `f` that lies
outside `BlumClass Φ g`. -/
theorem blum_compression_not_in_blumClass (Φ : BlumMeasure) :
    let g : ℕ → ℕ := fun n => n * n + 1
    ∃ f : ℕ →. ℕ, Partrec f ∧ (∀ n, (f n).Dom) ∧ ¬ BlumClass Φ g f := by
  intro g
  have hg : Computable g :=
    Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id Computable.id)
  obtain ⟨f, hf, hdom, hhard⟩ := blum_compression Φ g hg
  refine ⟨f, hf, hdom, fun hmem => ?_⟩
  rw [blumClass_iff] at hmem
  obtain ⟨c, hc, N₁, hN₁⟩ := hmem
  obtain ⟨N₂, hN₂⟩ := hhard c hc
  obtain ⟨m, hm_le, hm_eq⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hm_gt := hN₂ (max N₁ N₂) (le_max_right _ _) m hm_eq
  omega

/-- Negative boundary test when `Computable g` is dropped: the non-computable function
`g_max n = sup_{e ≤ n} cost(e, n)` dominates the cost of every total program for all sufficiently
large inputs `n`, so no total partial recursive function can exceed `g_max` almost everywhere. -/
theorem blum_compression_fails_without_computable_g (Φ : BlumMeasure) :
    ∃ g : ℕ → ℕ, ∀ f : ℕ →. ℕ, Partrec f → (∀ n, (f n).Dom) →
      ∃ c : Code, c.eval = f ∧
        ∀ N, ∃ n, N ≤ n ∧ ∃ m, Φ.cost c n = Part.some m ∧ ¬ (g n < m) := by
  classical
  let g : ℕ → ℕ := fun n =>
    (Finset.range (n + 1)).sup fun e =>
      ((Φ.cost (Denumerable.ofNat Code e) n).toOption).getD 0
  refine ⟨g, fun f hf hdom => ?_⟩
  obtain ⟨c, hc0⟩ := Code.exists_code.mp hf
  have hc : c.eval = f := by simpa [Part.map_id'] using hc0
  refine ⟨c, hc, fun N => ?_⟩
  let n : ℕ := max N (Encodable.encode c)
  have hcost_dom : (Φ.cost c n).Dom := (Φ.domain_axiom c n).mpr (hc.symm ▸ hdom n)
  let m : ℕ := (Φ.cost c n).get hcost_dom
  have hm_eq : Φ.cost c n = Part.some m := Part.eq_some_iff.mpr (Part.get_mem hcost_dom)
  refine ⟨n, le_max_left _ _, m, hm_eq, ?_⟩
  have hmem : Encodable.encode c ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have hle : ((Φ.cost (Denumerable.ofNat Code (Encodable.encode c)) n).toOption).getD 0 ≤ g n :=
    Finset.le_sup (f := fun e => ((Φ.cost (Denumerable.ofNat Code e) n).toOption).getD 0) hmem
  have hopt : (Φ.cost (Denumerable.ofNat Code (Encodable.encode c)) n).toOption = some m := by
    rw [Denumerable.ofNat_encode, hm_eq]
    simp
  rw [hopt] at hle
  dsimp only [Option.getD] at hle
  omega

end CSLibExtTest.Computability.Decidability.BlumCompression
