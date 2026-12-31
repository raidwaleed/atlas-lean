/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.TwoAgentIncentives

/-!
# Roth's impossibility at every market size from three, and its sharpness

Roth's impossibility theorem
(`MathlibExt.GameTheory.Matching.StableMechanism.not_exists_stable_strategyProof`) is proved for
one market, with three men and three women. Here it is extended to markets with `n` men and `n`
women for every `n ≥ 3`, on the same domain of complete strict preferences and perfect matchings.
For `n ≤ 2` the man-proposing deferred acceptance mechanism `orderDAMechanism n` and its
woman-proposing version are strategy-proof for every participant, so the threshold three is sharp.

The extension pads Roth's market with dummy pairs. Men and women `0, 1, 2` of `Fin n` rank one
another as in Roth's market and rank every participant of index `k ≥ 3` after them, in the order of
the index; man `k ≥ 3` ranks woman `k` first and the other women after her, in the order of the
index, and woman `k ≥ 3` ranks the men likewise. Every stable matching of the padded market matches
each dummy to the dummy of the same index, so it restricts to a stable matching of Roth's market,
and Roth's two manipulations carry over. The proof is derived here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Matching.GaleShapley

open MathlibExt.Combinatorics.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMechanism

namespace RothThreshold

variable {n : ℕ}

/-! ## Padded ranks -/

/-- The rank of `w` for participant `m` in the market on `Fin n` padded from ranks `r` on `Fin 3`:
`r` between participants of index below three, the index for a dummy seen by one of them, and for a
dummy `m` rank `0` for the participant of the same index and the index plus one for the others. -/
private def padRank (r : Fin 3 → Fin 3 → ℕ) (m w : Fin n) : ℕ :=
  if hm : (m : ℕ) < 3 then
    if hw : (w : ℕ) < 3 then r ⟨m, hm⟩ ⟨w, hw⟩ else w
  else if w = m then 0 else (w : ℕ) + 1

private theorem padRank_injective {r : Fin 3 → Fin 3 → ℕ} (hr : ∀ a, Function.Injective (r a))
    (hr3 : ∀ a b, r a b < 3) (m : Fin n) : Function.Injective (padRank r m) := by
  intro w w' h
  by_cases hm : (m : ℕ) < 3
  · by_cases hw : (w : ℕ) < 3 <;> by_cases hw' : (w' : ℕ) < 3
    · simp only [padRank, dite_eq_left hm, dite_eq_left hw, dite_eq_left hw'] at h
      exact Fin.ext (Fin.mk.inj (hr _ h))
    · simp only [padRank, dite_eq_left hm, dite_eq_left hw, dite_eq_right hw'] at h
      have := hr3 ⟨m, hm⟩ ⟨w, hw⟩
      omega
    · simp only [padRank, dite_eq_left hm, dite_eq_right hw, dite_eq_left hw'] at h
      have := hr3 ⟨m, hm⟩ ⟨w', hw'⟩
      omega
    · simp only [padRank, dite_eq_left hm, dite_eq_right hw, dite_eq_right hw'] at h
      exact Fin.ext h
  · by_cases hw : w = m <;> by_cases hw' : w' = m
    · rw [hw, hw']
    · simp only [padRank, dite_eq_right hm, ite_eq_left hw, ite_eq_right hw'] at h
      omega
    · simp only [padRank, dite_eq_right hm, ite_eq_right hw, ite_eq_left hw'] at h
      omega
    · simp only [padRank, dite_eq_right hm, ite_eq_right hw, ite_eq_right hw'] at h
      exact Fin.ext (by omega)

private theorem padRank_of_lt (r : Fin 3 → Fin 3 → ℕ) {m w : Fin n} (hm : (m : ℕ) < 3)
    (hw : (w : ℕ) < 3) : padRank r m w = r ⟨m, hm⟩ ⟨w, hw⟩ := by
  simp only [padRank, dite_eq_left hm, dite_eq_left hw]

private theorem padRank_castLE (hn : 3 ≤ n) (r : Fin 3 → Fin 3 → ℕ) (a b : Fin 3) :
    padRank r (Fin.castLE hn a) (Fin.castLE hn b) = r a b := by
  have ha : ((Fin.castLE hn a : Fin n) : ℕ) < 3 := by simp
  have hb : ((Fin.castLE hn b : Fin n) : ℕ) < 3 := by simp
  rw [padRank_of_lt r ha hb]
  have ea : (⟨(Fin.castLE hn a : ℕ), ha⟩ : Fin 3) = a := Fin.ext (by simp)
  have eb : (⟨(Fin.castLE hn b : ℕ), hb⟩ : Fin 3) = b := Fin.ext (by simp)
  rw [ea, eb]

private theorem padRank_congr {r r' : Fin 3 → Fin 3 → ℕ} {m : Fin n}
    (h : ∀ hm : (m : ℕ) < 3, r ⟨m, hm⟩ = r' ⟨m, hm⟩) : padRank r m = padRank r' m := by
  funext w
  by_cases hm : (m : ℕ) < 3
  · simp only [padRank, dite_eq_left hm, h hm]
  · simp only [padRank, dite_eq_right hm]

/-! ## Stable matchings of a padded market -/

/-- In a padded market every stable matching matches each dummy with the dummy of the same
index. -/
private theorem fix_of_isStable {r s : Fin 3 → Fin 3 → ℕ} {mp : MPrefs (Fin n) (Fin n)}
    {wp : WPrefs (Fin n) (Fin n)}
    (hmp : ∀ m a b, (mp m).lt a b ↔ padRank r m a < padRank r m b)
    (hwp : ∀ w a b, (wp w).lt a b ↔ padRank s w a < padRank s w b)
    {μ : PerfectMatching (Fin n) (Fin n)} (hμ : IsStable mp wp μ) (k : Fin n)
    (hk : 3 ≤ (k : ℕ)) : μ k = k := by
  by_contra hne
  have hk3 : ¬ (k : ℕ) < 3 := by omega
  have hne' : μ.symm k ≠ k := by
    intro e
    apply hne
    have := μ.apply_symm_apply k
    rwa [e] at this
  apply hμ k k
  rw [isBlockingPair_iff]
  refine ⟨(hmp _ _ _).2 ?_, (hwp _ _ _).2 ?_⟩
  · have h1 : padRank r k k = 0 := by simp [padRank, hk3]
    have h2 : padRank r k (μ k) = (μ k : ℕ) + 1 := by simp [padRank, hk3, hne]
    omega
  · have h1 : padRank s k k = 0 := by simp [padRank, hk3]
    have h2 : padRank s k (μ.symm k) = (μ.symm k : ℕ) + 1 := by simp [padRank, hk3, hne']
    omega

/-- A stable matching of a padded market restricts to a matching of the first three men and
women that is stable for the ranks `r` and `s`. -/
private theorem exists_restrict_of_isStable (hn : 3 ≤ n) {r s : Fin 3 → Fin 3 → ℕ}
    {mp : MPrefs (Fin n) (Fin n)} {wp : WPrefs (Fin n) (Fin n)}
    (hmp : ∀ m a b, (mp m).lt a b ↔ padRank r m a < padRank r m b)
    (hwp : ∀ w a b, (wp w).lt a b ↔ padRank s w a < padRank s w b)
    {μ : PerfectMatching (Fin n) (Fin n)} (hμ : IsStable mp wp μ) :
    ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ StableByRanks r s f ∧
      ∀ i, μ (Fin.castLE hn i) = Fin.castLE hn (f i) := by
  have hfix := fix_of_isStable hmp hwp hμ
  have hsmall : ∀ i : Fin n, (i : ℕ) < 3 → ((μ i : Fin n) : ℕ) < 3 := by
    intro i hi
    by_contra h3
    have e := hfix (μ i) (by omega)
    have e' : μ i = i := μ.injective e
    rw [e'] at h3
    exact h3 hi
  have hsmall' : ∀ w : Fin n, (w : ℕ) < 3 → ((μ.symm w : Fin n) : ℕ) < 3 := by
    intro w hw
    by_contra h3
    have e := hfix (μ.symm w) (by omega)
    rw [Equiv.apply_symm_apply] at e
    rw [← e] at h3
    exact h3 hw
  have hlt : ∀ i : Fin 3, ((Fin.castLE hn i : Fin n) : ℕ) < 3 := fun i => by simp
  let f : Fin 3 → Fin 3 := fun i => ⟨μ (Fin.castLE hn i), hsmall _ (hlt i)⟩
  have hf : ∀ i, μ (Fin.castLE hn i) = Fin.castLE hn (f i) := fun i => Fin.ext (by simp [f])
  refine ⟨f, ?_, ?_, hf⟩
  · intro i j hij
    apply Fin.castLE_injective hn
    apply μ.injective
    rw [hf, hf, hij]
  · unfold StableByRanks
    intro m w hblock
    obtain ⟨h1, h2⟩ := hblock
    apply hμ (Fin.castLE hn m) (Fin.castLE hn w)
    rw [isBlockingPair_iff]
    refine ⟨(hmp _ _ _).2 ?_, (hwp _ _ _).2 ?_⟩
    · rw [hf, padRank_castLE, padRank_castLE]
      exact h1
    · have hj := hsmall' (Fin.castLE hn w) (hlt w)
      let j : Fin 3 := ⟨_, hj⟩
      have hjc : μ.symm (Fin.castLE hn w) = Fin.castLE hn j := Fin.ext (by simp [j])
      have hfj : f j = w := by
        apply Fin.castLE_injective hn
        rw [← hf, ← hjc, Equiv.apply_symm_apply]
      rw [hjc, padRank_castLE, padRank_castLE]
      exact h2 j hfj

/-! ## Roth's market, padded -/

/-- The men's ranks in Roth's market after man `m₁` reports `w₂ ≻ w₃ ≻ w₁`. -/
private def menRankMisreport : Fin 3 → Fin 3 → ℕ :=
  ![rothManMisreportRank, rothMenRank 1, rothMenRank 2]

/-- The women's ranks in Roth's market after woman `w₁` reports `m₁ ≻ m₂ ≻ m₃`. -/
private def womenRankMisreport : Fin 3 → Fin 3 → ℕ :=
  ![rothWomanMisreportRank, rothWomenRank 1, rothWomenRank 2]

private theorem rothMenRank_injective : ∀ a, Function.Injective (rothMenRank a) := by decide

private theorem rothMenRank_lt : ∀ a b, rothMenRank a b < 3 := by decide

private theorem rothWomenRank_injective : ∀ a, Function.Injective (rothWomenRank a) := by
  decide

private theorem rothWomenRank_lt : ∀ a b, rothWomenRank a b < 3 := by decide

private theorem menRankMisreport_injective :
    ∀ a, Function.Injective (menRankMisreport a) := by decide

private theorem menRankMisreport_lt : ∀ a b, menRankMisreport a b < 3 := by decide

private theorem womenRankMisreport_injective :
    ∀ a, Function.Injective (womenRankMisreport a) := by decide

private theorem womenRankMisreport_lt : ∀ a b, womenRankMisreport a b < 3 := by decide

private theorem menRank_row : ∀ j : Fin 3, j ≠ 0 → rothMenRank j = menRankMisreport j := by
  decide

private theorem womenRank_row :
    ∀ j : Fin 3, j ≠ 0 → rothWomenRank j = womenRankMisreport j := by
  decide

private theorem womenRank_zero_lt :
    ∀ j : Fin 3, j ≠ 0 → rothWomenRank 0 0 < rothWomenRank 0 j := by
  decide

/-- After man `m₁`'s misreport, every stable matching of Roth's market matches `m₁` with `w₂`. -/
private theorem manMisreport_key :
    ∀ f : Fin 3 → Fin 3, Function.Injective f →
      StableByRanks menRankMisreport rothWomenRank f → f 0 = 1 := by
  decide

/-- After woman `w₁`'s misreport, every stable matching of Roth's market matches `m₁` with
`w₁`. -/
private theorem womanMisreport_key :
    ∀ f : Fin 3 → Fin 3, Function.Injective f →
      StableByRanks rothMenRank womenRankMisreport f → f 0 = 0 := by
  decide

/-- The men's preferences in Roth's market padded to `Fin n`. -/
private def menPrefs : MPrefs (Fin n) (Fin n) :=
  fun m => rankOrder (padRank rothMenRank m)
    (padRank_injective rothMenRank_injective rothMenRank_lt m)

/-- The women's preferences in Roth's market padded to `Fin n`. -/
private def womenPrefs : WPrefs (Fin n) (Fin n) :=
  fun w => rankOrder (padRank rothWomenRank w)
    (padRank_injective rothWomenRank_injective rothWomenRank_lt w)

/-- Man `m`'s report with the ranks of man `m₁`'s misreport in Roth's market, padded. -/
private def menMisreportOrder (m : Fin n) : StrictTotalOrder (Fin n) :=
  rankOrder (padRank menRankMisreport m)
    (padRank_injective menRankMisreport_injective menRankMisreport_lt m)

/-- Woman `w`'s report with the ranks of woman `w₁`'s misreport in Roth's market, padded. -/
private def womenMisreportOrder (w : Fin n) : StrictTotalOrder (Fin n) :=
  rankOrder (padRank womenRankMisreport w)
    (padRank_injective womenRankMisreport_injective womenRankMisreport_lt w)

private theorem menMisreport_lt (hn : 3 ≤ n) (m a b : Fin n) :
    (Function.update menPrefs (Fin.castLE hn 0) (menMisreportOrder (Fin.castLE hn 0)) m).lt
        a b ↔
      padRank menRankMisreport m a < padRank menRankMisreport m b := by
  by_cases hm : m = Fin.castLE hn 0
  · subst hm
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hm]
    have hrow : padRank rothMenRank m = padRank menRankMisreport m := by
      apply padRank_congr
      intro hm3
      apply menRank_row
      intro e
      apply hm
      ext
      simpa using congrArg Fin.val e
    change padRank rothMenRank m a < padRank rothMenRank m b ↔ _
    rw [hrow]

private theorem womenMisreport_lt (hn : 3 ≤ n) (w a b : Fin n) :
    (Function.update womenPrefs (Fin.castLE hn 0) (womenMisreportOrder (Fin.castLE hn 0))
        w).lt a b ↔
      padRank womenRankMisreport w a < padRank womenRankMisreport w b := by
  by_cases hw : w = Fin.castLE hn 0
  · subst hw
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hw]
    have hrow : padRank rothWomenRank w = padRank womenRankMisreport w := by
      apply padRank_congr
      intro hw3
      apply womenRank_row
      intro e
      apply hw
      ext
      simpa using congrArg Fin.val e
    change padRank rothWomenRank w a < padRank rothWomenRank w b ↔ _
    rw [hrow]

/-- After man `m₁`'s misreport, every stable matching of the padded market matches `m₁` with
`w₂`. -/
private theorem manMisreport_partner (hn : 3 ≤ n) {μ : PerfectMatching (Fin n) (Fin n)}
    (hμ : IsStable
      (Function.update menPrefs (Fin.castLE hn 0) (menMisreportOrder (Fin.castLE hn 0)))
      womenPrefs μ) :
    μ (Fin.castLE hn 0) = Fin.castLE hn 1 := by
  obtain ⟨f, hinj, hst, hf⟩ := exists_restrict_of_isStable hn (s := rothWomenRank)
    (menMisreport_lt hn) (fun _ _ _ => Iff.rfl) hμ
  rw [hf, manMisreport_key f hinj hst]

/-- After woman `w₁`'s misreport, every stable matching of the padded market matches `m₁` with
`w₁`. -/
private theorem womanMisreport_partner (hn : 3 ≤ n) {μ : PerfectMatching (Fin n) (Fin n)}
    (hμ : IsStable menPrefs
      (Function.update womenPrefs (Fin.castLE hn 0) (womenMisreportOrder (Fin.castLE hn 0)))
      μ) :
    μ (Fin.castLE hn 0) = Fin.castLE hn 0 := by
  obtain ⟨f, hinj, hst, hf⟩ := exists_restrict_of_isStable hn (r := rothMenRank)
    (fun _ _ _ => Iff.rfl) (womenMisreport_lt hn) hμ
  rw [hf, womanMisreport_key f hinj hst]

/-- In the padded market woman `w₁` prefers man `m₁` to every other man. -/
private theorem womenPrefs_zero_lt (hn : 3 ≤ n) {k : Fin n} (hk : k ≠ Fin.castLE hn 0) :
    (womenPrefs (Fin.castLE hn 0)).lt (Fin.castLE hn 0) k := by
  change padRank rothWomenRank (Fin.castLE hn 0) (Fin.castLE hn 0) <
    padRank rothWomenRank (Fin.castLE hn 0) k
  rw [padRank_castLE]
  by_cases hk3 : (k : ℕ) < 3
  · have hkc : k = Fin.castLE hn ⟨k, hk3⟩ := Fin.ext (by simp)
    have hj : (⟨k, hk3⟩ : Fin 3) ≠ 0 := fun e => hk (by rw [hkc, e])
    rw [hkc, padRank_castLE]
    exact womenRank_zero_lt _ hj
  · have h3 : ((Fin.castLE hn 0 : Fin n) : ℕ) < 3 := by simp
    have h0 : rothWomenRank 0 0 = 0 := by decide
    simp only [padRank, dite_eq_left h3, dite_eq_right hk3]
    omega

/-! ## The threshold -/

/-- **Roth's impossibility at every size from three.** For `n ≥ 3`, no matching mechanism on
markets with `n` men and `n` women, complete strict preferences and perfect matchings is stable and
makes truthful revelation a dominant strategy for every man and every woman. -/
private theorem not_exists_stable_strategyProof_of_three_le (hn : 3 ≤ n) :
    ¬ ∃ h : MatchingMechanism (Fin n) (Fin n), IsStableMechanism h ∧ IsStrategyProof h := by
  rintro ⟨h, hh, hm, hw⟩
  by_cases h0 : h menPrefs womenPrefs (Fin.castLE hn 0) = Fin.castLE hn 0
  · apply hm (Fin.castLE hn 0) menPrefs womenPrefs (menMisreportOrder (Fin.castLE hn 0))
    rw [manMisreport_partner hn (hh _ _), h0]
    change padRank rothMenRank (Fin.castLE hn 0) (Fin.castLE hn 1) <
      padRank rothMenRank (Fin.castLE hn 0) (Fin.castLE hn 0)
    rw [padRank_castLE, padRank_castLE]
    decide
  · apply hw (Fin.castLE hn 0) menPrefs womenPrefs (womenMisreportOrder (Fin.castLE hn 0))
    have e : (h menPrefs (Function.update womenPrefs (Fin.castLE hn 0)
        (womenMisreportOrder (Fin.castLE hn 0)))).symm (Fin.castLE hn 0) = Fin.castLE hn 0 :=
      (Equiv.symm_apply_eq _).2 (womanMisreport_partner hn (hh _ _)).symm
    rw [e]
    have hne : (h menPrefs womenPrefs).symm (Fin.castLE hn 0) ≠ Fin.castLE hn 0 := by
      intro e'
      apply h0
      have := (h menPrefs womenPrefs).apply_symm_apply (Fin.castLE hn 0)
      rwa [e'] at this
    exact womenPrefs_zero_lt hn hne

/-- Below three, man-proposing deferred acceptance is strategy-proof for every participant. -/
private theorem orderDAMechanism_strategyProof_of_le_two (hn : n ≤ 2) :
    IsStrategyProof (orderDAMechanism n) := by
  rcases (by omega : n ≤ 1 ∨ n = 2) with h1 | rfl
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 h1
    refine ⟨fun m => ?_, fun w => ?_⟩
    · intro mp wp T hlt
      rw [Subsingleton.elim (orderDAMechanism n (Function.update mp m T) wp m)
        (orderDAMechanism n mp wp m)] at hlt
      exact (mp m).irrefl _ hlt
    · intro mp wp T hlt
      rw [Subsingleton.elim ((orderDAMechanism n mp (Function.update wp w T)).symm w)
        ((orderDAMechanism n mp wp).symm w)] at hlt
      exact (wp w).irrefl _ hlt
  · exact orderDAMechanism_two_strategyProof

/-- Exchanging the roles of the two sides keeps a mechanism strategy-proof for every participant. -/
private theorem swap_strategyProof {h : MatchingMechanism (Fin n) (Fin n)}
    (hsp : IsStrategyProof h) :
    IsStrategyProof (fun mp wp => (h wp mp).symm : MatchingMechanism (Fin n) (Fin n)) := by
  obtain ⟨hm, hw⟩ := hsp
  refine ⟨fun m => ?_, fun w => ?_⟩
  · intro mp wp T
    exact hw m wp mp T
  · intro mp wp T
    simpa only [Equiv.symm_symm] using hm w wp mp T

end RothThreshold

open RothThreshold in
/-- **Roth's impossibility for every market size `n ≥ 3`, and possibility for `n ≤ 2`.** Take
markets with `n` men and `n` women, complete strict preferences on each side and perfect
matchings, and call a matching mechanism strategy-proof when truthful revelation is a dominant
strategy for every man and every woman (`IsStrategyProof`).

1. For every `n ≥ 3`, no matching mechanism is both stable and strategy-proof.
2. For every `n ≤ 2`, man-proposing deferred acceptance (`orderDAMechanism n`) is strategy-proof
   for every man and also for every woman, and so is woman-proposing deferred acceptance, the
   mechanism `fun mp wp => (orderDAMechanism n wp mp).symm` that runs it with the women
   proposing. In particular a stable and strategy-proof mechanism exists, and the threshold
   `n = 3` is sharp.

Part 1 extends Roth's theorem as `not_exists_stable_strategyProof` states it, for one market with
three men and three women (A. E. Roth, *The economics of matching: stability and incentives*,
Mathematics of Operations Research 7(4) (1982), 617–628), by padding that market with `n - 3`
dummy pairs: dummy man `k` and dummy woman `k` rank each other first, and the other participants
in the order of their index. See also J. Schummer and R. V. Vohra, *Mechanism design without
money*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory,
Cambridge University Press (2007). The padding argument and part 2 are derived here. -/
theorem roth_impossibility_threshold :
    (∀ n : ℕ, 3 ≤ n →
      ¬ ∃ h : MatchingMechanism (Fin n) (Fin n), IsStableMechanism h ∧ IsStrategyProof h) ∧
    ∀ n : ℕ, n ≤ 2 →
      IsStrategyProof (orderDAMechanism n) ∧
      IsStrategyProof
        (fun mp wp => (orderDAMechanism n wp mp).symm : MatchingMechanism (Fin n) (Fin n)) ∧
      ∃ h : MatchingMechanism (Fin n) (Fin n), IsStableMechanism h ∧ IsStrategyProof h := by
  refine ⟨fun _ hn => not_exists_stable_strategyProof_of_three_le hn, fun n hn => ?_⟩
  have hsp := orderDAMechanism_strategyProof_of_le_two hn
  refine ⟨hsp, swap_strategyProof hsp, orderDAMechanism n, ?_, hsp⟩
  intro mp wp
  exact (orderDAMechanism_optimal mp wp).1

end Cslib.Algorithms.Lean.Matching.GaleShapley
