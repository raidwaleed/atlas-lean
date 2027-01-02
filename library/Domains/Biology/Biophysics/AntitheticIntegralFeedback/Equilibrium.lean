/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A balanced law from a drift inequality on a countable class -/

noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Filter Topology Set

variable {σ : Type} [DecidableEq σ] {q : σ → σ → ℝ} {Λ : Set σ} {w : σ → ℝ}

namespace Drift

private def scale (q : σ → σ → ℝ) (w : σ → ℝ) (x : σ) := 1 + totalRate q x + w x

private lemma one_le (h : Drift q Λ w) (x : σ) : 1 ≤ scale q w x := by
  unfold scale
  linarith [h.pos x, h.nonneg x]

private lemma spos (h : Drift q Λ w) (x : σ) : 0 < scale q w x := zero_lt_one.trans_le (h.one_le x)

private def kernel (h : Drift q Λ w) : Module.End ℝ (σ → ℝ) where
  toFun f x := f x + gen q f x / scale q w x
  map_add' f g := by
    funext x
    have he : gen q (f+g) x = gen q f x + gen q g x := by
      rw [gen, gen, gen, ← (h.sum x (fun y => f y - f x)).tsum_add (h.sum x (fun y => g y - g x))]
      exact tsum_congr fun y => by simp only [Pi.add_apply]; ring
    simp only [he, Pi.add_apply]; ring
  map_smul' c f := by
    funext x
    have he : gen q (c • f) x = c * gen q f x := by
      rw [gen, gen, ← tsum_mul_left]
      exact tsum_congr fun y => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [he, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma ker_pos (h : Drift q Λ w) {f : σ → ℝ} (hf : ∀ x ∈ Λ, 0 ≤ f x) :
    ∀ x ∈ Λ, 0 ≤ h.kernel f x := by
  intro x hx
  have he : gen q f x = (∑' y, edge q x y * f y) - totalRate q x * f x := by
    simp only [gen, mul_sub]
    rw [Summable.tsum_sub (h.sum x f) ((h.row x).mul_right (f x)).summable,
      ((h.row x).mul_right (f x)).tsum_eq]
  have hi : 0 ≤ ∑' y, edge q x y * f y := by
    apply tsum_nonneg
    intro y
    rcases (h.nn x y).eq_or_lt with hy | hy
    · rw [← hy, zero_mul]
    exact mul_nonneg hy.le (hf _ (h.closed x hx y hy))
  change 0 ≤ f x + gen q f x / scale q w x
  rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ (h.spos _), he]
  unfold scale
  linarith [hf x hx, mul_nonneg (h.nonneg x) (hf x hx)]

private lemma ker_const (h : Drift q Λ w) (c : ℝ) : h.kernel (fun _ => c) = fun _ => c := by
  funext x
  change c + gen q (fun _ => c) x / scale q w x = c
  simp [gen]

private def avg (h : Drift q Λ w) (x : σ) (n : ℕ) : (σ → ℝ) →ₗ[ℝ] ℝ :=
  ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n+1), (LinearMap.proj x).comp (h.kernel ^ i)

private lemma avg_app (h : Drift q Λ w) (x : σ) (n : ℕ) (f : σ → ℝ) :
    h.avg x n f = (∑ i ∈ Finset.range (n+1), (h.kernel ^ i) f x) / (n+1 : ℝ) := by
  simp [avg, LinearMap.sum_apply, div_eq_inv_mul]

private lemma ker_iter (h : Drift q Λ w) {f : σ → ℝ} (hf : ∀ y ∈ Λ, 0 ≤ f y) (n : ℕ) :
    ∀ y ∈ Λ, 0 ≤ (h.kernel ^ n) f y := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h.ker_pos ih

private lemma avg_mono (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) (n : ℕ) {f g : σ → ℝ}
    (hfg : ∀ y ∈ Λ, f y ≤ g y) : h.avg x n f ≤ h.avg x n g := by
  rw [← sub_nonneg, ← map_sub, avg_app]
  exact div_nonneg (Finset.sum_nonneg fun i _ => h.ker_iter
    (fun y hy => sub_nonneg.mpr (hfg y hy)) i x hx) (by positivity)

private lemma avg_const (h : Drift q Λ w) (x : σ) (n : ℕ) (c : ℝ) :
    h.avg x n (fun _ => c) = c := by
  have he (i : ℕ) : (h.kernel ^ i) (fun _ => c) = fun _ => c := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ', mul_apply_eq_comp, hi, h.ker_const]
  rw [avg_app]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ _ (by positivity)

private lemma telescope (h : Drift q Λ w) (x : σ) (n : ℕ) (f : σ → ℝ) :
    h.avg x n (h.kernel f - f) = ((h.kernel ^ (n+1)) f x - f x) / (n + 1 : ℝ) := by
  rw [avg_app]
  simp only [map_sub, Pi.sub_apply, ← mul_apply_eq_comp, ← pow_succ]
  rw [Finset.sum_range_sub (fun i => (h.kernel ^ i) f x)]
  simp

private def delta (y : σ) (z : σ) : ℝ := if y = z then 1 else 0

private def atom (q : σ → σ → ℝ) (w : σ → ℝ) (y z : σ) := delta y z / scale q w z

private def weight (h : Drift q Λ w) (x : σ) (n : ℕ) (y : σ) := h.avg x n (atom q w y)

private lemma weight_mem (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) (n : ℕ) :
    h.weight x n ∈ Icc (fun _ => (0 : ℝ)) (fun _ => 1) := by
  constructor
  · intro y
    change 0 ≤ h.avg x n (atom q w y)
    rw [← h.avg_const x n 0]
    exact h.avg_mono hx n fun z _ => div_nonneg (by simp [delta]; split <;> norm_num) (h.spos z).le
  · intro y
    change h.avg x n (atom q w y) ≤ 1
    rw [← h.avg_const x n 1]
    refine h.avg_mono hx n fun z _ => (div_le_iff₀ (h.spos z)).mpr ?_
    rw [one_mul]
    exact le_trans (by unfold delta; split <;> norm_num : delta y z ≤ 1) (h.one_le z)

private lemma represent (h : Drift q Λ w) (x : σ) (n : ℕ) (F : Finset σ) (f : σ → ℝ) :
    ∑ y ∈ F, h.weight x n y * f y = h.avg x n (∑ y ∈ F, f y • atom q w y) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

private lemma eval (F : Finset σ) (f : σ → ℝ) (z : σ) :
    (∑ y ∈ F, f y • atom q w y) z = (if z ∈ F then f z else 0) / scale q w z := by
  simp [Finset.sum_apply, atom, delta, ← mul_div_assoc, ← Finset.sum_div]

private lemma budget (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) (n : ℕ) (F : Finset σ) :
    ∑ y ∈ F, h.weight x n y * scale q w y ≤ 1 := by
  rw [h.represent, ← h.avg_const x n 1]
  apply h.avg_mono hx
  intro z _
  rw [eval, div_le_iff₀ (h.spos z), one_mul]
  split
  · exact le_rfl
  · exact (h.spos z).le

private lemma inequality (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) (n : ℕ) (F : Finset σ) (y : σ) :
    ∑ z ∈ F, h.weight x n z * edge q z y ≤ h.weight x n y * totalRate q y + 1 / (n + 1 : ℝ) := by
  have hk (z : σ) : gen q (delta y) z = edge q z y - totalRate q z * delta y z := by
    simp only [gen, mul_sub]
    rw [Summable.tsum_sub (h.sum z (delta y)) ((h.row z).mul_right _).summable,
      ((h.row z).mul_right _).tsum_eq]
    simp [delta]
  have hv : (h.kernel ^ (n+1)) (delta y) x ≤ 1 := by
    have h' := h.ker_iter (f := (fun _ => 1) - delta y) (fun z _ => by
      simp [delta]; split <;> norm_num) (n+1) x hx
    have he (i : ℕ) : (h.kernel ^ i) (fun _ => 1) = fun _ => 1 := by
      induction i with
      | zero => simp
      | succ i hi => rw [pow_succ', mul_apply_eq_comp, hi, h.ker_const]
    rwa [map_sub, he, Pi.sub_apply, sub_nonneg] at h'
  let f := fun z => edge q z y
  rw [h.represent x n F f]
  have hl : h.avg x n (∑ z ∈ F, f z • atom q w z) ≤
      h.avg x n (totalRate q y • atom q w y + (h.kernel (delta y) - delta y)) := by
    apply h.avg_mono hx
    intro z _
    rw [eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    change _ ≤ _ + (delta y z + gen q (delta y) z / scale q w z - delta y z)
    rw [hk, atom, add_sub_cancel_left, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (h.spos z).le
    have hh : totalRate q y * delta y z = totalRate q z * delta y z := by
      by_cases hy : y = z <;> simp [delta, hy]
    rw [hh, add_sub_cancel]
    split
    · exact le_rfl
    · exact h.nn _ _
  rw [map_add, map_smul, smul_eq_mul, h.telescope, mul_comm (totalRate q y)] at hl
  exact hl.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_iff_le_add.mpr (hv.trans (le_add_of_nonneg_right
      (by unfold delta; split <;> norm_num))))
    (by positivity)))

private lemma core (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) :
    ∃ (B D : ℝ) (F : Finset σ), ∀ n : ℕ,
      1 / 2 - D / (n + 1 : ℝ) ≤ ∑ y ∈ F, h.weight x n y * B := by
  obtain ⟨V, hv, C, hd⟩ := h.foster
  let F := (h.proper (2*(C+1))).toFinset
  refine ⟨C+1, V x, F, fun n => ?_⟩
  have hi : h.avg x n ((h.kernel V - V) + fun _ => 1/2) ≤
      h.avg x n (∑ y ∈ F, (C+1) • atom q w y) := by
    apply h.avg_mono hx
    intro z hz
    rw [eval F (fun _ => C+1), Pi.add_apply, Pi.sub_apply]
    change V z + gen q V z / scale q w z - V z + 1/2 ≤ _
    rw [add_sub_cancel_left, le_div_iff₀ (h.spos _), add_mul, div_mul_cancel₀ _ (h.spos z).ne']
    split
    · unfold scale; linarith [hd z hz, h.nonneg z, h.pos z]
    · rename_i hn
      have hp : ¬ w z ≤ 2*(C+1) := by simpa [F] using hn
      unfold scale
      linarith [hd z hz, h.pos z]
  rw [map_add, h.telescope, h.avg_const, ← h.represent x n F (fun _ => C+1)] at hi
  refine le_trans ?_ hi
  have hpos := div_nonneg (h.ker_iter (f := V) (fun z _ => hv z) (n+1) x hx)
    (show (0 : ℝ) ≤ n + 1 by positivity)
  rw [sub_div]; linarith

private lemma vanish (h : Drift q Λ w) {x : σ} (hx : x ∈ Λ) (n : ℕ) {z : σ} (hz : z ∉ Λ) :
    h.weight x n z = 0 := by
  refine le_antisymm ?_ ((h.weight_mem hx n).1 z)
  rw [weight, ← h.avg_const x n 0]
  apply h.avg_mono hx
  intro y hy
  simp [atom, delta, show z ≠ y from fun he => hz (he ▸ hy)]

private lemma cluster [Countable σ] (h : Drift q Λ w) :
    ∃ a : σ → ℝ, (∀ y, 0 ≤ a y) ∧ (∃ x, 0 < a x) ∧ (∀ y, y ∉ Λ → a y = 0) ∧
    Summable (fun x => a x * scale q w x) ∧
    (∀ y, (∑' x, a x * edge q x y) ≤ a y * totalRate q y) := by
  obtain ⟨x, hx⟩ := h.ne
  obtain ⟨a, ha, φ, hφ, he⟩ := isCompact_Icc.tendsto_subseq (h.weight_mem hx)
  have hn : ∀ y, 0 ≤ a y := ha.1
  have hs (F : Finset σ) (f : σ → ℝ) :
      Tendsto (fun n => ∑ y ∈ F, h.weight x (φ n) y * f y) atTop (𝓝 (∑ y ∈ F, a y * f y)) :=
    tendsto_finsetSum F fun i _ => (tendsto_pi_nhds.mp he i).mul_const _
  have hd (D : ℝ) : Tendsto (fun n => D / (φ n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  refine ⟨a, hn, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, D, F, hf⟩ := h.core hx
    have hi := le_of_tendsto_of_tendsto ((hd D).const_sub (1/2)) (hs F (fun _ => B))
      (Eventually.of_forall fun n => hf (φ n))
    by_contra! hh
    have haz (y : σ) := le_antisymm (hh y) (hn y)
    simp [haz] at hi
    norm_num at hi
  · intro z hz
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp he z)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h.vanish hx (φ n) hz).symm))
  · refine summable_of_sum_le (c := 1) (fun y => mul_nonneg (hn _) (h.spos _).le) fun F => ?_
    exact le_of_tendsto (hs F _) (Eventually.of_forall fun n => h.budget hx (φ n) F)
  · intro y
    refine Real.tsum_le_of_sum_le (fun z => mul_nonneg (hn _) (h.nn _ _)) fun F => ?_
    have hi := le_of_tendsto_of_tendsto (hs F (fun z => edge q z y))
      (((tendsto_pi_nhds.mp he y).mul_const (totalRate q y)).add (hd 1))
      (Eventually.of_forall fun n => h.inequality hx (φ n) F y)
    rwa [add_zero] at hi

private lemma no_defect (h : Drift q Λ w) {a : σ → ℝ} (hn : ∀ y, 0 ≤ a y)
    (hr : Summable (fun y => a y * totalRate q y))
    (hi : ∀ y, (∑' x, a x * edge q x y) ≤ a y * totalRate q y) (y : σ) :
    HasSum (fun x => a x * edge q x y) (a y * totalRate q y) := by
  have ht := h.traffic hn hr
  have hs : Summable (fun y => ∑' x, a x * edge q x y) := ht.prod_symm.prod
  apply (ht.prod_symm.prod_factor y).hasSum_iff.mpr
  refine (hi y).eq_or_lt.resolve_right fun hlt => ?_
  have he := hs.tsum_lt_tsum hi hlt hr
  rw [Summable.tsum_comm (f := fun x z => a x * edge q x z) ht] at he
  exact he.ne (tsum_congr fun x => ((h.row x).mul_left _).tsum_eq)

public lemma equilibrium [Countable σ] (h : Drift q Λ w) :
    ∃ π, Balance q π ∧ (∀ x, 0 < π x ↔ x ∈ Λ) ∧ Summable (fun x => π x * w x) := by
  obtain ⟨a, hn, ⟨x, hx⟩, hz, hs, hi⟩ := h.cluster
  have ha : Summable a := Summable.of_nonneg_of_le hn (fun y =>
    le_mul_of_one_le_right (hn y) (h.one_le y)) hs
  have ht : 0 < ∑' y, a y := ha.tsum_pos hn x hx
  have hr : Summable (fun y => a y * totalRate q y) := by
    refine .of_nonneg_of_le (fun y => mul_nonneg (hn _) (h.pos _).le)
      (fun y => mul_le_mul_of_nonneg_left ?_ (hn y)) hs
    unfold scale; linarith [h.nonneg y]
  have hw : Summable (fun y => a y * w y) := by
    refine .of_nonneg_of_le (fun y => mul_nonneg (hn _) (h.nonneg _))
      (fun y => mul_le_mul_of_nonneg_left ?_ (hn y)) hs
    unfold scale; linarith [h.pos y]
  have he := h.no_defect hn hr hi
  have hp (y : σ) : 0 < a y ↔ y ∈ Λ := by
    refine ⟨fun hy => by_contra fun hy' => hy.ne' (hz y hy'), fun hy => ?_⟩
    have path := h.irr x (by_contra fun hnx => hx.ne' (hz _ hnx)) y hy
    clear hy
    induction path with
    | refl => exact hx
    | @tail u v _ huv ih =>
      have hl := (he v).summable.le_tsum u fun i _ => mul_nonneg (hn i) (h.nn _ _)
      rw [(he v).tsum_eq] at hl
      exact pos_of_mul_pos_left ((mul_pos ih huv).trans_le hl) (h.pos _).le
  let π := fun y => a y / ∑' z, a z
  have hp' (y : σ) : 0 < π y ↔ y ∈ Λ := by
    dsimp only [π]
    rw [← hp, div_pos_iff_of_pos_right ht]
  refine ⟨π, ⟨h.toRates, ?_, fun y => div_nonneg (hn _) ht.le, ?_, ?_,
    fun u hu v hv => h.irr u ((hp' u).mp hu) v ((hp' v).mp hv)⟩, hp', ?_⟩
  · simpa [π, ht.ne'] using ha.hasSum.div_const (∑' y, a y)
  · simpa only [π, div_mul_eq_mul_div] using hr.div_const (∑' y, a y)
  · intro y
    simpa only [π, div_mul_eq_mul_div] using (he y).div_const (∑' y, a y)
  · simpa only [π, div_mul_eq_mul_div] using hw.div_const (∑' y, a y)

end Drift
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
