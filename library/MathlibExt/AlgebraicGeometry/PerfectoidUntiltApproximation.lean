/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel
public import MathlibExt.AlgebraicGeometry.HuberPairPointCriteria
public import MathlibExt.AlgebraicGeometry.PerfectoidSpaCompact
import MathlibExt.RingTheory.Perfectoid.WittValuationBound

/-!
# Uniform approximation before identifying the two adic spectra

For a distinguished Witt quotient, a single sharp representative approximates a multiple
of the uniformizer at every point, up to a fixed power of the uniformizer. The argument
uses the integral model and valuations, without an identification of the point spaces.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel

open WittVector MathlibExt.RingTheory.CompleteHuberPairModels
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open MathlibExt.RingTheory.Perfectoid.WittUntilt.Internal
open MathlibExt.RingTheory.Perfectoid.WittValuationBound.Internal

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [CharP A p] [PerfectRing A p]
  (M : PerfectModel p A)

/-- The map from Witt representatives to the Tate ring. -/
abbrev evalWitt : WittVector p A →+* M.untilt.ring := M.inc.comp (Untilt.mk M.ξ)

/-- The valuation at a point of the untilt, with no assumption on its rank. -/
abbrev val (v : M.untilt.Space) :
    Valuation M.untilt.ring (@ValuativeRel.ValueGroupWithZero M.untilt.ring _ v.1.relation) :=
  @ValuativeRel.valuation M.untilt.ring _ v.1.relation

private theorem pi_mem (v : M.untilt.Space) : M.val v (M.sh M.ϖ) ≠ 0 :=
  ((M.isUnit_inc_root 0).map (M.val v)).ne_zero

private theorem pi_lt (v : M.untilt.Space) : M.val v (M.sh M.ϖ) < 1 := by
  let := v.1.relation
  exact lt_of_not_ge (fun h ↦ M.untilt.not_one_vle M.isTopologicallyNilpotent_inc_root_zero v
    ((M.val v).one_vle_iff.mpr h))

private theorem p_eq : (p : M.untilt.ring) =
    -M.evalWitt (teichmuller p M.ϖ * (teichmuller p M.ϖ * M.z)) := by
  have h : M.evalWitt M.ξ = 0 := by
    rw [evalWitt, RingHom.comp_apply, (Untilt.mk_eq_zero_iff.mpr (dvd_refl M.ξ)), map_zero]
  rw [M.ξ_eq, map_add, map_natCast] at h
  rw [← mul_assoc, ← sq]
  exact eq_neg_of_add_eq_zero_left h

/-- The distinguished Witt relation makes p topologically nilpotent. -/
theorem p_nilpotent : IsTopologicallyNilpotent (p : M.untilt.ring) := by
  have h : (p : M.untilt.ring) = M.sh M.ϖ *
      M.evalWitt (-(teichmuller p M.ϖ * M.z)) := by
    rw [M.p_eq, map_mul, map_neg, mul_neg]
    rfl
  rw [h]
  exact HuberPair.isTopologicallyNilpotent_mul M.isTopologicallyNilpotent_inc_root_zero
    (M.inc_mem _)

variable {M}

omit [PerfectRing A p] in
private theorem tail_bounded {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation A Γ} {c : A} (hc : u c ≠ 0) {w : WittVector p A} {a : A}
    (h : IsBoundedBy u (u c) (teichmuller p a + (p : WittVector p A) * w)) :
    u a ≤ u c ∧ IsBoundedBy u (u c) w := by
  have ha : u a ≤ u c := by
    have h₀ := h 0
    change u (constantCoeff (teichmuller p a + (p : WittVector p A) * w)) ≤ _ at h₀
    simpa only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      constantCoeff_apply, teichmuller_coeff_zero, pow_zero, pow_one] using h₀
  refine ⟨ha, fun i ↦ ?_⟩
  have h' := (h.sub hc (isBoundedBy_teichmuller ha)) (i + 1)
  rw [add_sub_cancel_left, mul_comm (p : WittVector p A), mul_charP_coeff_succ,
    map_pow, pow_succ, pow_mul] at h'
  exact (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).mp h'

variable (M) (v : M.untilt.Space)
  (u : Valuation A (@ValuativeRel.ValueGroupWithZero M.untilt.ring _ v.1.relation))
  (hu : ∀ a, u a = M.val v (M.sh a))

include hu in
private theorem coeff_bound (w : WittVector p A) (i : ℕ) :
    u ((teichmuller p M.ϖ * w).coeff i) ≤ 1 := by
  let := v.1.relation
  rw [hu]
  apply (M.val v).vle_one_iff.mp
  apply v.2.2
  rw [M.sh_mem_plus_iff, teichmuller_mul_coeff]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero i hp.out.ne_zero)
  rw [hj, pow_succ', mul_assoc]
  exact M.plus_mem _

include hu in
private theorem eval_bound {w : WittVector p A} {c : A} (hc : u c ≠ 0)
    (h : IsBoundedBy u (u c) w) : M.val v (M.evalWitt w) ≤ u c := by
  have hn : {a | M.val v a < M.val v (M.sh c)} ∈ nhds (0 : M.untilt.ring) := by
    let := v.1.relation
    have ho : IsOpen {a | M.val v a < M.val v (M.sh c)} := by
      simpa only [← (M.val v).vlt_iff_lt] using v.2.1 (M.sh c)
    refine ho.mem_nhds ?_
    change M.val v 0 < _
    rw [map_zero, ← hu]
    exact zero_lt_iff.mpr hc
  obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_subset M.p_nilpotent hn
  suffices ∀ k : ℕ, ∀ w : WittVector p A, IsBoundedBy u (u c) w →
      ∃ z : WittVector p A, M.val v (M.evalWitt w - (p : M.untilt.ring) ^ k * M.evalWitt z) ≤ u c by
    obtain ⟨z, hz⟩ := this n w h
    have hpz : M.val v ((p : M.untilt.ring) ^ n * M.evalWitt z) ≤ u c := by
      rw [hu]
      exact (hn _ (M.inc_mem _)).le
    simpa using (M.val v).map_add_le hz hpz
  intro k
  induction k with
  | zero =>
    intro w _
    exact ⟨w, by simp⟩
  | succ k ih =>
    intro w hw
    obtain ⟨w', hw'⟩ := exists_eq_teichmuller_add w
    have hw₁ : IsBoundedBy u (u c)
        (teichmuller p (w.coeff 0) + (p : WittVector p A) * w') := by rw [← hw']; exact hw
    obtain ⟨ha, hb⟩ := tail_bounded hc hw₁
    obtain ⟨z, hz⟩ := ih w' hb
    refine ⟨z, ?_⟩
    have he : M.evalWitt w - (p : M.untilt.ring) ^ (k + 1) * M.evalWitt z =
        M.sh (w.coeff 0) + p * (M.evalWitt w' - (p : M.untilt.ring) ^ k * M.evalWitt z) := by
      nth_rewrite 1 [hw']
      rw [map_add, map_mul, map_natCast, pow_succ', mul_sub, ← mul_assoc, ← add_sub_assoc]
      rfl
    rw [he]
    apply (M.val v).map_add_le (by rwa [← hu])
    have hp1 : M.val v (p : M.untilt.ring) ≤ 1 := by
      let := v.1.relation
      exact (M.val v).vle_one_iff.mp (v.2.2 _ (HuberPair.mem_plus_of_isTopologicallyNilpotent
        M.p_nilpotent))
    rw [map_mul]
    exact (mul_le_of_le_one_left' hp1).trans hz

include hu in
private theorem pi_ne : u M.ϖ ≠ 0 := by rw [hu]; exact M.pi_mem v

private def correction (b : WittVector p A) : WittVector p A :=
  teichmuller p M.ϖ * ((teichmuller p M.ϖ * M.z) * b)

private theorem split_eval {w b : WittVector p A}
    (hb : w = teichmuller p (w.coeff 0) + (p : WittVector p A) * b) :
    M.evalWitt w = M.sh (w.coeff 0) - M.evalWitt (M.correction b) := by
  nth_rewrite 1 [hb]
  rw [map_add, map_mul, map_natCast, M.p_eq, neg_mul, ← map_mul, correction,
    mul_assoc (teichmuller p M.ϖ), sub_eq_add_neg]
  rfl

include hu in
private theorem correction_bound {w b : WittVector p A} {j : ℕ}
    (hb : w = teichmuller p (w.coeff 0) + (p : WittVector p A) * b)
    (h : IsBoundedBy u (u (M.ϖ ^ j)) w) :
    IsBoundedBy u (u (M.ϖ ^ (j + 1))) (M.correction b) := by
  have hc : u (M.ϖ ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (M.pi_ne v u hu)
  have h' : IsBoundedBy u (u (M.ϖ ^ j))
      (teichmuller p (w.coeff 0) + (p : WittVector p A) * b) := by rw [← hb]; exact h
  have h₁ := (tail_bounded hc h').2.mul hc (M.coeff_bound v u hu M.z)
  intro i
  rw [correction, teichmuller_mul_coeff, map_mul, map_pow, pow_succ' M.ϖ, map_mul, mul_pow]
  exact mul_le_mul' le_rfl (h₁ i)

private def GoodLift (x : M.untilt.ring) (r : ℕ) (w : WittVector p A) : Prop :=
  M.evalWitt w = x ∧ ∀ v : M.untilt.Space,
    ∀ u : Valuation A (@ValuativeRel.ValueGroupWithZero M.untilt.ring _ v.1.relation),
    (∀ a, u a = M.val v (M.sh a)) → ∀ j ≤ r, M.val v x ≤ u (M.ϖ ^ j) →
      IsBoundedBy u (u (M.ϖ ^ j)) w

private theorem exists_goodLift (d : WittVector p A) (r : ℕ) :
    ∃ w, M.GoodLift (M.sh M.ϖ * M.evalWitt d) r w := by
  induction r with
  | zero =>
    refine ⟨teichmuller p M.ϖ * d, map_mul M.evalWitt _ _, ?_⟩
    intro v u hu j hj _ i
    rw [Nat.eq_zero_of_le_zero hj, pow_zero, map_one, one_pow]
    exact M.coeff_bound v u hu d i
  | succ r ih =>
    obtain ⟨w, hw, hg⟩ := ih
    obtain ⟨b, hb⟩ := exists_eq_teichmuller_add w
    have he := (M.split_eval hb).symm.trans hw
    refine ⟨teichmuller p (w.coeff 0) - M.correction b, ?_, ?_⟩
    · rw [map_sub]
      exact he
    intro v u hu j hj hx
    have hle : u M.ϖ ≤ 1 := by rw [hu]; exact (M.pi_lt v).le
    have hc : u (M.ϖ ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (M.pi_ne v u hu)
    have hd : IsBoundedBy u (u (M.ϖ ^ j)) (M.correction b) := by
      have hprev : M.val v (M.sh M.ϖ * M.evalWitt d) ≤ u (M.ϖ ^ (j - 1)) := by
        refine hx.trans ?_
        rw [map_pow, map_pow]
        exact pow_le_pow_of_le_one zero_le hle (by omega)
      have hstep := M.correction_bound v u hu hb (hg v u hu (j - 1) (by omega) hprev)
      intro i
      refine (hstep i).trans (pow_le_pow_left₀ zero_le ?_ _)
      rw [map_pow, map_pow]
      exact pow_le_pow_of_le_one zero_le hle (by omega)
    have ha : u (w.coeff 0) ≤ u (M.ϖ ^ j) := by
      rw [hu (w.coeff 0), sub_eq_iff_eq_add.mp he]
      exact (M.val v).map_add_le hx (M.eval_bound v u hu hc hd)
    exact (isBoundedBy_teichmuller ha).sub hc hd

/-- Let $x$ be the product of the parameter $π$ with the image of a Witt vector. For each
natural number $l$, a single sharp representative has the same value as $x$ at every point
where sharp induces a valuation on the perfect ring, except that both values may instead
be at most the value of $π^l$ at that point. -/
theorem exists_uniform_sharp (d : WittVector p A) (l : ℕ) :
    ∃ a : A, ∀ v : M.untilt.Space,
      ∀ u : Valuation A (@ValuativeRel.ValueGroupWithZero M.untilt.ring _ v.1.relation),
      (∀ b, u b = M.val v (M.sh b)) →
      let x := M.sh M.ϖ * M.evalWitt d
      M.val v (M.sh a) = M.val v x ∨
        (M.val v x ≤ u M.ϖ ^ l ∧ M.val v (M.sh a) ≤ u M.ϖ ^ l) := by
  obtain ⟨w, hw, hg⟩ := M.exists_goodLift d l
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add w
  have he := (M.split_eval hb).symm.trans hw
  refine ⟨w.coeff 0, ?_⟩
  intro v u hu x
  by_cases hlow : M.val v x ≤ u M.ϖ ^ l
  · refine Or.inr ⟨hlow, ?_⟩
    have h := hg v u hu l le_rfl (by rwa [map_pow]) 0
    rwa [pow_zero, pow_one, map_pow, hu (w.coeff 0)] at h
  left
  have h0 : M.val v x ≤ 1 := by
    let := v.1.relation
    exact (M.val v).vle_one_iff.mp (v.2.2 _ (HuberPair.mem_plus_of_isTopologicallyNilpotent
      (HuberPair.isTopologicallyNilpotent_mul M.isTopologicallyNilpotent_inc_root_zero
        (M.inc_mem _))))
  obtain ⟨j, hj, hx, hnext⟩ : ∃ j ≤ l, M.val v x ≤ u M.ϖ ^ j ∧
      u M.ϖ ^ (j + 1) < M.val v x := by
    by_contra hne
    push Not at hne
    apply hlow
    suffices ∀ j ≤ l, M.val v x ≤ u M.ϖ ^ j from this l le_rfl
    intro j
    induction j with
    | zero => exact fun _ ↦ by rwa [pow_zero]
    | succ j ih => exact fun hk ↦ hne j (by omega) (ih (by omega))
  have hstep := M.correction_bound v u hu hb (hg v u hu j hj (by rwa [map_pow]))
  have hc : u (M.ϖ ^ (j + 1)) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (M.pi_ne v u hu)
  have hh := M.eval_bound v u hu hc hstep
  rw [map_pow] at hh
  apply (M.val v).map_eq_of_sub_lt
  rw [show M.sh (w.coeff 0) - x = M.evalWitt (M.correction b) from sub_eq_iff_eq_add.mpr
    ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))]
  exact hh.trans_lt hnext

end MathlibExt.AlgebraicGeometry.PerfectoidUntiltModel.Internal.PerfectModel
