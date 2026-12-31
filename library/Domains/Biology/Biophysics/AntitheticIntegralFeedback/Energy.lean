/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Model
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dissipation for bounded densities of a balanced jump process -/

@[expose] public noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Filter Topology Set

variable {σ : Type} [DecidableEq σ] {q : σ → σ → ℝ} {π : σ → ℝ}

lemma Rates.row (h : Rates q) (x : σ) : HasSum (edge q x) (totalRate q x) :=
  (summable_of_hasFiniteSupport (h.fin x)).hasSum

lemma Rates.sum (h : Rates q) (x : σ) (g : σ → ℝ) : Summable (fun y => edge q x y * g y) :=
  summable_of_hasFiniteSupport ((h.fin x).subset fun _ hy => left_ne_zero_of_mul hy)

lemma Rates.traffic (h : Rates q) (hn : ∀ x, 0 ≤ π x)
    (hr : Summable (fun x => π x * totalRate q x)) :
    Summable (fun z : σ × σ => π z.1 * edge q z.1 z.2) := by
  refine (summable_prod_of_nonneg (f := fun z : σ × σ => π z.1 * edge q z.1 z.2)
    fun _ => mul_nonneg (hn _) (h.nn _ _)).mpr
    ⟨fun x => ((h.row x).mul_left (π x)).summable, ?_⟩
  exact hr.congr fun x => ((h.row x).mul_left (π x)).tsum_eq.symm

private lemma bounded_prod {ι : Type} {a f : ι → ℝ} {B : ℝ} (ha : Summable a)
    (hb : ∀ i, |f i| ≤ B) : Summable (fun i => a i * f i) := by
  refine .of_norm_bounded (ha.abs.mul_right B) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

namespace Balance

variable (h : Balance q π)

include h

private lemma both (f : σ → ℝ) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    (∑' z : σ × σ, π z.1 * edge q z.1 z.2 * f z.2) =
       ∑' z : σ × σ, π z.1 * edge q z.1 z.2 * f z.1 := by
  have ht := h.traffic h.nnπ h.rate
  have hi := bounded_prod ht (f := fun z => f z.2) fun z => hf _
  have ho := bounded_prod ht (f := fun z => f z.1) fun z => hf _
  rw [ho.tsum_prod, hi.tsum_prod, ← Summable.tsum_comm (f := fun x y => π x * edge q x y * f y) hi]
  exact tsum_congr fun y => ((h.flow y).mul_right (f y)).tsum_eq.trans
    (((h.row y).mul_left (π y)).mul_right (f y)).tsum_eq.symm

lemma increments (f : σ → ℝ) {B : ℝ} (hf : ∀ i j, 0 < edge q i j → |f j - f i| ≤ B)
    : HasSum (fun x => π x * gen q f x) 0 := by
  let a := fun z : σ × σ => π z.1 * edge q z.1 z.2
  have ht : Summable a := h.traffic h.nnπ h.rate
  let cut (n : ℕ) (x : σ) := max (-(n : ℝ)) (min n (f x))
  have hc (n : ℕ) (x : σ) : |cut n x| ≤ n := abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (min_le_left _ _)⟩
  have hl (x : σ) : ∀ᶠ n in atTop, cut n x = f x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)] with n hn
    dsimp only [cut]
    rw [min_eq_right (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1]
  let g := fun (n : ℕ) (z : σ × σ) => a z * (cut n z.2 - cut n z.1)
  let d := fun z : σ × σ => a z * (f z.2 - f z.1)
  have hg (n : ℕ) : ∑' z, g n z = 0 := by
    simp only [g, mul_sub]
    rw [Summable.tsum_sub (bounded_prod ht fun z => hc n z.2)
      (bounded_prod ht fun z => hc n z.1), h.both (cut n) (hc n), sub_self]
  have ha (z : σ × σ) : 0 ≤ a z := mul_nonneg (h.nnπ _) (h.nn _ _)
  have hd (z : σ × σ) : ‖d z‖ ≤ a z * B := by
    rcases (h.nn z.1 z.2).eq_or_lt with e | e
    · simp [d, a, ← e]
    dsimp only [d]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha _)]
    exact mul_le_mul_of_nonneg_left (hf _ _ e) (ha _)
  have ht' : Tendsto (fun n => ∑' z, g n z) atTop (𝓝 (∑' z, d z)) := by
    refine tendsto_tsum_of_dominated_convergence (ht.mul_right B) (fun z => ?_)
      (Eventually.of_forall fun n z => ?_)
    · apply tendsto_const_nhds.congr'
      filter_upwards [hl z.1, hl z.2] with n h1 h2
      simp [g, d, h1, h2]
    · refine le_trans ?_ (hd z)
      simp only [g, d, Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simp only [cut, abs_le, max_def, min_def]
      split_ifs <;> constructor <;> linarith [le_abs_self (f z.2 - f z.1),
        neg_le_abs (f z.2 - f z.1), Nat.cast_nonneg (α := ℝ) n]
  have hd0 := tendsto_nhds_unique ht' (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (hg n).symm))
  have hs : Summable d := .of_norm_bounded (ht.mul_right B) hd
  refine (hs.hasSum_iff.mpr hd0).prod_fiberwise fun x => ?_
  simpa only [d, a, gen, mul_assoc] using ((h.sum x (fun y => f y - f x)).hasSum.mul_left (π x))

end Balance

-- Forward equation for the subdistribution carried by finite jump intervals.
def incoming (q : σ → σ → ℝ) (p : σ → ℝ) (y : σ) := ∑' x, p x * edge q x y

def speed (q : σ → σ → ℝ) (p : σ → ℝ) (y : σ) := incoming q p y - p y * totalRate q y

-- A solution of the forward equation dominated by a fixed multiple of a balanced law.
structure Forward (q : σ → σ → ℝ) (π : σ → ℝ) (C : ℝ) (p : ℝ → σ → ℝ) : Prop
    extends Balance q π where
  cpos : 0 < C
  bound : ∀ t, 0 ≤ t → ∀ x, p t x ∈ Icc 0 (C * π x)
  cont : ∀ x, ContinuousOn (fun t => p t x) (Ici 0)
  diff : ∀ x t, 0 < t → HasDerivAt (fun s => p s x) (speed q (p t) x) t
  init : HasSum (p 0) 1

namespace Forward

variable {C : ℝ} {p : ℝ → σ → ℝ} (h : Forward q π C p)

private def r (π : σ → ℝ) (p : ℝ → σ → ℝ) (t : ℝ) (x : σ) := p t x / π x - 1

private def energy (π : σ → ℝ) (p : ℝ → σ → ℝ) (t : ℝ) := ∑' x, π x * r π p t x ^ 2

private def loss (q : σ → σ → ℝ) (π : σ → ℝ) (p : ℝ → σ → ℝ) (t : ℝ) :=
  ∑' z : σ × σ, π z.1 * edge q z.1 z.2 * (r π p t z.1 - r π p t z.2) ^ 2

include h

private lemma fact {t : ℝ} (ht : 0 ≤ t) (x : σ) : π x * (r π p t x + 1) = p t x := by
  rw [r, sub_add_cancel]
  rcases (h.nnπ x).eq_or_lt with he | he
  · have := h.bound t ht x
    rw [← he, mul_zero] at this
    rw [← he, zero_mul, le_antisymm this.2 this.1]
  exact mul_div_cancel₀ _ he.ne'

private lemma r_bound {t : ℝ} (ht : 0 ≤ t) (x : σ) : |r π p t x| ≤ C + 1 := by
  have hb := h.bound t ht x
  have hl := div_nonneg hb.1 (h.nnπ x)
  have hu : p t x / π x ≤ C := by
    rcases (h.nnπ x).eq_or_lt with he | he
    · simpa [← he] using h.cpos.le
    exact (div_le_iff₀ he).mpr hb.2
  rw [r, abs_le]
  constructor <;> linarith [h.cpos]

private lemma r_sq {t : ℝ} (ht : 0 ≤ t) (x : σ) : |r π p t x ^ 2| ≤ (C + 1) ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.r_bound ht x) _

private lemma loss_sum {t : ℝ} (ht : 0 ≤ t) : Summable (fun z : σ × σ =>
    π z.1 * edge q z.1 z.2 * (r π p t z.1 - r π p t z.2) ^ 2) := by
  refine bounded_prod (h.traffic h.nnπ h.rate) (B := ((C+1) + (C+1))^2) fun z => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (h.r_bound ht _) (h.r_bound ht _))) _

private lemma incoming_sum {t : ℝ} (ht : 0 ≤ t) (y : σ) :
    Summable (fun x => p t x * edge q x y) := by
  refine .of_norm_bounded ((h.flow y).summable.mul_left C) fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.bound t ht x).1 (h.nn _ _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound t ht x).2 (h.nn _ _)

private lemma speed_bound {t : ℝ} (ht : 0 ≤ t) (y : σ) :
    ‖speed q (p t) y‖ ≤ C * (π y * totalRate q y) := by
  have lo : 0 ≤ incoming q (p t) y := tsum_nonneg fun x => mul_nonneg (h.bound _ ht x).1 (h.nn _ _)
  have hi : incoming q (p t) y ≤ C * (π y * totalRate q y) := by
    rw [incoming, ← ((h.flow y).mul_left C).tsum_eq]
    refine (h.incoming_sum ht y).tsum_le_tsum (fun x => ?_) ((h.flow y).mul_left C).summable
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.bound _ ht x).2 (h.nn _ _)
  have he := mul_le_mul_of_nonneg_right (h.bound _ ht y).2 (h.pos y).le
  rw [speed, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [mul_nonneg (h.bound _ ht y).1 (h.pos y).le]

lemma mass {t : ℝ} (ht : 0 ≤ t) : HasSum (p t) 1 := by
  have sum {s : ℝ} (hs : 0 ≤ s) : Summable (p s) := by
    refine .of_norm_bounded (h.prob.summable.mul_left C) fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.bound _ hs x).1]
    exact (h.bound _ hs x).2
  have der (s : ℝ) (hs : 0 < s) : HasDerivAt (fun u => ∑' x, p u x) 0 s := by
    have hr : Summable (fun x => p s x * totalRate q x) := by
      refine .of_norm_bounded (h.rate.mul_left C) fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.bound _ hs.le x).1 (h.pos _).le),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.bound _ hs.le x).2 (h.pos _).le
    have ht' := h.traffic (fun x => (h.bound _ hs.le x).1) hr
    refine (hasDerivAt_tsum_of_isPreconnected (g := fun x u => p u x)
      (g' := fun x u => speed q (p u) x) (h.rate.mul_left C) isOpen_Ioi isPreconnected_Ioi
      h.diff (fun x u hu => h.speed_bound (le_of_lt hu) x) hs (sum hs.le) hs).congr_deriv ?_
    simp only [speed, incoming]
    have hi : Summable (fun y => ∑' x, p s x * edge q x y) := ht'.prod_symm.prod
    rw [Summable.tsum_sub hi hr, Summable.tsum_comm (f := fun x y =>
      p s x * edge q x y) ht', sub_eq_zero]
    exact tsum_congr fun x => ((h.row x).mul_left _).tsum_eq
  apply (sum ht).hasSum_iff.mpr
  rcases ht.eq_or_lt with he | he
  · rw [← he, h.init.tsum_eq]
  have hc : ContinuousOn (fun u => ∑' x, p u x) (Icc 0 t) := by
    refine continuousOn_tsum (f := fun x u => p u x) (fun x => (h.cont x).mono Icc_subset_Ici_self)
      (h.prob.summable.mul_left C) fun x u hu => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h.bound _ hu.1 x).1]
    exact (h.bound _ hu.1 x).2
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) he hc fun s hs => der s hs.1
  rw [h.init.tsum_eq, eq_div_iff (sub_ne_zero.mpr he.ne')] at hu
  linarith

private lemma dissipation {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun x => 2 * r π p t x * speed q (p t) x) (-loss q π p t) := by
  let a := fun z : σ × σ => π z.1 * edge q z.1 z.2
  let u := r π p t
  have ht' : Summable a := h.traffic h.nnπ h.rate
  have hi := bounded_prod ht' (f := fun z => u z.2 ^ 2) fun z => h.r_sq ht z.2
  have ho := bounded_prod ht' (f := fun z => u z.1 ^ 2) fun z => h.r_sq ht z.1
  have hz : HasSum (fun z : σ × σ => a z * u z.1 ^ 2 - a z * u z.2 ^ 2 -
      a z * (u z.1 - u z.2) ^ 2) (-loss q π p t) := by
    have he := (ho.hasSum.sub hi.hasSum).sub (h.loss_sum ht).hasSum
    have eq : (∑' z, a z * u z.2 ^ 2) = ∑' z, a z * u z.1 ^ 2 :=
      h.both (fun x => u x ^ 2) (h.r_sq ht)
    rw [eq, sub_self, zero_sub] at he
    exact he
  refine ((Equiv.prodComm σ σ).hasSum_iff.mpr hz).prod_fiberwise fun y => ?_
  have hv : HasSum (fun x => p t x * edge q x y - π x * edge q x y * (u y + 1))
      (speed q (p t) y) := by
    have he := (h.incoming_sum ht y).hasSum.sub ((h.flow y).mul_right (u y + 1))
    rw [mul_right_comm (π y), show π y * (u y + 1) = p t y from h.fact ht y] at he
    exact he
  refine (hv.mul_left (2 * u y)).congr_fun fun x => ?_
  symm
  change 2 * u y * (p t x * edge q x y - π x * edge q x y * (u y + 1)) =
    a (x,y) * u x ^ 2 - a (x,y) * u y ^ 2 - a (x,y) * (u x - u y) ^ 2
  rw [← show π x * (u x + 1) = p t x from h.fact ht x]
  dsimp only [a]
  ring

private lemma energy_diff {t : ℝ} (ht : 0 < t) : HasDerivAt (energy π p) (-loss q π p t) t := by
  refine (hasDerivAt_tsum_of_isPreconnected (g := fun x u => π x * r π p u x ^ 2)
    (g' := fun x u => 2 * r π p u x * speed q (p u) x)
    ((h.rate.mul_left C).mul_left (2 * (C + 1))) isOpen_Ioi isPreconnected_Ioi ?_ ?_ ht
    (bounded_prod h.prob.summable (h.r_sq ht.le)) ht).congr_deriv (h.dissipation ht.le).tsum_eq
  · intro x s hs
    have d := ((((h.diff x s hs).div_const (π x)).sub_const 1).pow 2).const_mul (π x)
    apply d.congr_deriv
    rcases (h.nnπ x).eq_or_lt with he | he
    · have hh := h.speed_bound (le_of_lt hs) x
      rw [← he, zero_mul, mul_zero, norm_le_zero_iff] at hh
      rw [hh, ← he, zero_mul, mul_zero]
    · simp only [r, Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
      field_simp
  · intro x s hs
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.r_bound (le_of_lt hs) x) (by norm_num))
      (h.speed_bound (le_of_lt hs) x) (norm_nonneg _) (by have := h.cpos; positivity)

private lemma energy_mono : AntitoneOn (energy π p) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ ht => (h.energy_diff ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (h.energy_diff (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(h.energy_diff (interior_subset ht)).deriv]
    exact neg_nonpos.mpr (tsum_nonneg fun z =>
      mul_nonneg (mul_nonneg (h.nnπ _) (h.nn _ _)) (sq_nonneg _))

private lemma small_loss : ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
    Tendsto (fun n => loss q π p (s n)) atTop (𝓝 0) := by
  let e := fun n : ℕ => energy π p (n + 1)
  have hm : Antitone e := fun m n hmn => h.energy_mono (show 0 < (m : ℝ) + 1 by positivity)
    (show 0 < (n : ℝ) + 1 by positivity) (by gcongr)
  have hb : BddBelow (range e) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact tsum_nonneg fun x => mul_nonneg (h.nnπ x) (sq_nonneg _)⟩
  have hl := tendsto_atTop_ciInf hm hb
  have ex (n : ℕ) : ∃ s, (n : ℝ) + 1 < s ∧ loss q π p s = e n - e (n+1) := by
    have hc : ContinuousOn (energy π p) (Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1)) :=
      fun _ hu =>
        (h.energy_diff (lt_of_lt_of_le (by positivity) hu.1)).continuousAt.continuousWithinAt
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ (fun u => -loss q π p u)
      (lt_add_one _) hc fun _ hu => h.energy_diff (lt_trans (by positivity) hu.1)
    refine ⟨s, hs.1, ?_⟩
    simp only [e, Nat.cast_add, Nat.cast_one]
    rw [add_sub_cancel_left, div_one] at he
    linarith
  choose s hs he using ex
  refine ⟨s, fun n => lt_trans (by positivity) (hs n),
    tendsto_atTop_mono (fun n => (lt_trans (lt_add_one _) (hs n)).le)
      tendsto_natCast_atTop_atTop, ?_⟩
  simp_rw [he]
  simpa only [sub_self, Function.comp_def] using hl.sub (hl.comp (tendsto_add_atTop_nat 1))

omit h in
private lemma zero_of_sq {ι : Type} {l : Filter ι} {u : ι → ℝ} {b : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hb : Tendsto b l (𝓝 0)) (hu : ∀ᶠ i in l, a * u i ^ 2 ≤ b i) :
    Tendsto u l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu, hb.eventually (gt_mem_nhds (by positivity : 0 < a * ε ^ 2))] with i hi hi'
  rw [Real.dist_eq, sub_zero]
  by_contra! hh
  apply (hi.trans_lt hi').not_ge
  rw [← sq_abs (u i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hh 2) ha.le

private lemma energy_zero : Tendsto (energy π p) atTop (𝓝 0) := by
  obtain ⟨s, hs, _, hl⟩ := h.small_loss
  have he (x y : σ) (hx : 0 < π x) (hxy : 0 < edge q x y) : 0 < π y := by
    have hle := (h.flow y).summable.le_tsum x (fun i _ => mul_nonneg (h.nnπ i) (h.nn i y))
    rw [(h.flow y).tsum_eq] at hle
    exact pos_of_mul_pos_left ((mul_pos hx hxy).trans_le hle) (h.pos _).le
  have hp (x y : σ) (hx : 0 < π x) (hy : 0 < π y) :
      Tendsto (fun n => r π p (s n) x - r π p (s n) y) atTop (𝓝 0) := by
    have path := h.irr x hx y hy
    clear hy
    suffices 0 < π y ∧ Tendsto (fun n => r π p (s n) x - r π p (s n) y) atTop (𝓝 0) from this.2
    induction path with
    | refl => simpa using And.intro hx (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
    | @tail y z _ hyz ih =>
      have hh : Tendsto (fun n => r π p (s n) y - r π p (s n) z) atTop (𝓝 0) := by
        refine zero_of_sq (mul_pos ih.1 hyz) hl (Eventually.of_forall fun n => ?_)
        exact (h.loss_sum (hs n).le).le_tsum (y,z) fun i _ =>
          mul_nonneg (mul_nonneg (h.nnπ _) (h.nn _ _)) (sq_nonneg _)
      refine ⟨he y z ih.1 hyz, ?_⟩
      simpa only [sub_add_sub_cancel, add_zero] using ih.2.add hh
  have hr (x : σ) (hx : 0 < π x) : Tendsto (fun n => r π p (s n) x) atTop (𝓝 0) := by
    let u := fun (n : ℕ) (y : σ) => π y * (r π p (s n) x - r π p (s n) y)
    have hh : Tendsto (fun n => ∑' y, u n y) atTop (𝓝 (∑' _ : σ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (h.prob.summable.mul_right ((C+1) + (C+1)))
        (fun y => ?_) (Eventually.of_forall fun n y => ?_)
      · rcases (h.nnπ y).eq_or_lt with hh | hh
        · simp [u, ← hh]
        simpa only [mul_zero] using (hp x y hx hh).const_mul (π y)
      · simp only [u, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nnπ y)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (h.r_bound (hs n).le _)
          (h.r_bound (hs n).le _))) (h.nnπ y)
    rw [tsum_zero] at hh
    apply hh.congr'
    filter_upwards with n
    have hu : HasSum (u n) (1 * (r π p (s n) x + 1) - 1) := by
      refine ((h.prob.mul_right _).sub (h.mass (hs n).le)).congr_fun fun y => ?_
      dsimp only [u]
      rw [← h.fact (hs n).le y]
      ring
    rw [hu.tsum_eq, one_mul, add_sub_cancel_right]
  have hl' : Tendsto (fun n => energy π p (s n)) atTop (𝓝 (∑' _ : σ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (h.prob.summable.mul_right ((C+1)^2))
      (f := fun n y => π y * r π p (s n) y ^ 2) (fun y => ?_) (Eventually.of_forall fun n y => ?_)
    · rcases (h.nnπ y).eq_or_lt with hh | hh
      · simp [← hh]
      simpa using ((hr y hh).pow 2).const_mul (π y)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nnπ y)]
      exact mul_le_mul_of_nonneg_left (h.r_sq (hs n).le _) (h.nnπ y)
  rw [tsum_zero] at hl'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hl'.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (s n)] with t ht'
  have hn' : 0 ≤ energy π p t := tsum_nonneg fun x => mul_nonneg (h.nnπ _) (sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn']
  exact (h.energy_mono (hs n) ((hs n).trans_le ht') ht').trans_lt hn

lemma converge (x : σ) : Tendsto (fun t => p t x) atTop (𝓝 (π x)) := by
  rcases (h.nnπ x).eq_or_lt with he | he
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← h.fact ht x, ← he, zero_mul]
  have hr : Tendsto (fun t => r π p t x) atTop (𝓝 0) := by
    refine zero_of_sq he h.energy_zero ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (bounded_prod h.prob.summable (h.r_sq ht)).le_tsum x fun i _ =>
      mul_nonneg (h.nnπ _) (sq_nonneg _)
  have hl := (hr.add_const 1).const_mul (π x)
  rw [zero_add, mul_one] at hl
  exact hl.congr' ((eventually_ge_atTop 0).mono fun _ ht => h.fact ht x)

end Forward
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
