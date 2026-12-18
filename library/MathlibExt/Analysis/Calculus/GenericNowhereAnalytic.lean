/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.GDelta.Basic
public import MathlibExt.Analysis.Calculus.SmoothUnitInterval
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Generic smooth functions on `[0, 1]` are nowhere analytic

Proves Morgenstern's Baire category theorem on `Real.SmoothUnitInterval`: in the Fréchet topology
of uniform convergence of all derivatives on `[0, 1]`, there is a dense `Gδ` set of smooth
functions that are real analytic at no point of `[0, 1]`.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Topology

namespace Real.SmoothUnitInterval

local notation "J" => Icc (0 : ℝ) 1
local notation "extJ" => IccExtend (zero_le_one : (0 : ℝ) ≤ 1)

/-- The closed set of smooth functions on `[0, 1]` admitting a point `x ∈ [0, 1]` where every
`n`-th derivative satisfies the Cauchy-type bound `|f^{(n)}(x)| ≤ M * n! * M^n`. -/
private def cauchyBoundedSet (M : ℕ) : Set SmoothUnitInterval :=
  {f | ∃ x : J, ∀ n : ℕ, |jet f n x| ≤ (M : ℝ) * (n.factorial : ℝ) * (M : ℝ) ^ n}

/-- Any function analytic within `[0, 1]` at some `x ∈ [0, 1]` lies in `cauchyBoundedSet M` for
some `M : ℕ`. -/
private lemma mem_cauchyBoundedSet_of_analyticWithinAt {f : SmoothUnitInterval} {x : J}
    (hf : AnalyticWithinAt ℝ (extJ f) J x) :
    ∃ M : ℕ, f ∈ cauchyBoundedSet M := by
  rcases hf with ⟨p, r, hp⟩
  -- Choose `0 < ρ < r ≤ p.radius` to bound `‖p n‖ * ρ^n`.
  obtain ⟨ρ_enn, hρ_pos, hρ_lt⟩ := exists_between hp.r_pos
  have hρ_ne_top : ρ_enn ≠ ⊤ := ne_top_of_lt hρ_lt
  set ρ : NNReal := ρ_enn.toNNReal
  have hρ_coe : (ρ : ENNReal) = ρ_enn := ENNReal.coe_toNNReal hρ_ne_top
  have hρ_pos' : (0 : ℝ) < (ρ : ℝ) := by
    have : (0 : ENNReal) < (ρ : ENNReal) := hρ_coe.symm ▸ hρ_pos
    exact_mod_cast (ENNReal.coe_pos.mp this)
  have hρ_lt_rad : (ρ : ENNReal) < p.radius := lt_of_lt_of_le (hρ_coe.symm ▸ hρ_lt) hp.r_le
  have hsumm : Summable fun n => ‖p n‖ * (ρ : ℝ) ^ n :=
    p.summable_norm_mul_pow hρ_lt_rad
  have hzero : Tendsto (fun n => ‖p n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hzero 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖p k‖ * (ρ : ℝ) ^ k
  have hC_bound : ∀ n : ℕ, ‖p n‖ * (ρ : ℝ) ^ n ≤ C := fun n => by
    by_cases hn : n < N₀
    · have hle : ‖p n‖ * (ρ : ℝ) ^ n ≤ ∑ k ∈ Finset.range N₀, ‖p k‖ * (ρ : ℝ) ^ k :=
        Finset.single_le_sum (f := fun k => ‖p k‖ * (ρ : ℝ) ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr hn)
      linarith
    · have hlt := hN₀ n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N₀, ‖p k‖ * (ρ : ℝ) ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max C ((ρ : ℝ)⁻¹))
  have hCM : C ≤ (M : ℝ) := (le_max_left _ _).trans hM.le
  have hρM : (ρ : ℝ)⁻¹ ≤ (M : ℝ) := (le_max_right _ _).trans hM.le
  refine ⟨M, x, fun n => ?_⟩
  have hderiv : jet f n x = (n.factorial : ℝ) * p n (fun _ => 1) := by
    change iteratedDerivWithin n (extJ f) J (x : ℝ) = _
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      hp.iteratedFDerivWithin_eq_sum_of_completeSpace uniqueDiffOn_Icc_zero_one x.2 (fun _ => 1)]
    simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
  have hcoeff : |p n (fun _ => 1)| ≤ ‖p n‖ := by
    have hle := (p n).le_opNorm (fun _ : Fin n => (1 : ℝ))
    rw [Real.norm_eq_abs] at hle
    exact le_trans hle (by simp)
  have hnorm : |jet f n x| ≤ (n.factorial : ℝ) * ‖p n‖ := by
    rw [hderiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
  have hmul : ‖p n‖ = (‖p n‖ * (ρ : ℝ) ^ n) * ((ρ : ℝ)⁻¹) ^ n := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_pos'.ne', one_pow, mul_one]
  calc |jet f n x|
      ≤ (n.factorial : ℝ) * ‖p n‖ := hnorm
    _ = (‖p n‖ * (ρ : ℝ) ^ n) * (n.factorial : ℝ) * ((ρ : ℝ)⁻¹) ^ n := by
        conv_lhs => rw [hmul]
        ring
    _ ≤ C * (n.factorial : ℝ) * ((ρ : ℝ)⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC_bound n) (Nat.cast_nonneg _))
          (by positivity)
    _ ≤ (M : ℝ) * (n.factorial : ℝ) * (M : ℝ) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCM (Nat.cast_nonneg _))
          (pow_le_pow_left₀ (by positivity) hρM n) (by positivity) (by positivity)

/-- Each `cauchyBoundedSet M` is closed in `SmoothUnitInterval`, by compactness of `[0, 1]`. -/
private lemma isClosed_cauchyBoundedSet (M : ℕ) : IsClosed (cauchyBoundedSet M) := by
  let K : Set (SmoothUnitInterval × J) :=
    ⋂ n : ℕ, {p : SmoothUnitInterval × J |
      |jet p.1 n p.2| ≤ (M : ℝ) * (n.factorial : ℝ) * (M : ℝ) ^ n}
  have hK : IsClosed K := by
    refine isClosed_iInter fun n => ?_
    have hcont : Continuous (fun p : SmoothUnitInterval × J => |jet p.1 n p.2|) := by
      have h1 : Continuous (fun p : SmoothUnitInterval × J => (jet p.1 n, p.2)) :=
        ((continuous_apply n).comp isClosedEmbedding_jet.continuous).prodMap continuous_id
      exact continuous_abs.comp (continuous_eval.comp h1)
    exact isClosed_le hcont continuous_const
  have himg : Prod.fst '' K = cauchyBoundedSet M := by
    ext f
    simp only [mem_image, Prod.exists, K, mem_iInter, mem_ofPred_eq, cauchyBoundedSet]
    constructor
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨f, x, hx, rfl⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace K hK

/-- The `k`-th derivative of `t ↦ cos (w * t + c)` is `w^k * cos (w * t + c + k * (π / 2))`. -/
private lemma iteratedDeriv_cos_affine (w c : ℝ) (k : ℕ) :
    ∀ t : ℝ, iteratedDeriv k (fun u => Real.cos (w * u + c)) t =
      w ^ k * Real.cos (w * t + c + (k : ℝ) * (Real.pi / 2)) := by
  induction k generalizing c with
  | zero =>
    intro t
    simp
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u => Real.cos (w * u + c)) =
        fun u => w * Real.cos (w * u + (c + Real.pi / 2)) := by
      ext u
      have h1 : HasDerivAt (fun v => w * v + c) w u := by
        simpa using ((hasDerivAt_id u).const_mul w).add_const c
      have h2 := h1.cos
      rw [h2.deriv, show w * u + (c + Real.pi / 2) = (w * u + c) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
      ring
    rw [hderiv, iteratedDeriv_const_mul_field, ih (c + Real.pi / 2) t]
    push_cast
    rw [pow_succ']
    ring_nf

/-- Adding a smooth perturbation `t ↦ δ * cos (w * t)` shifts the `k`-th jet by
`δ * w^k * cos (w * x + k * (π / 2))`. -/
private noncomputable def addCos (f : SmoothUnitInterval) (δ w : ℝ) : SmoothUnitInterval :=
  ofContDiffOn (g := fun u => extJ f u + δ * Real.cos (w * u))
    (f.contDiffOn.add
      ((contDiff_const (c := δ)).mul
        (Real.contDiff_cos.comp ((contDiff_const (c := w)).mul contDiff_id))).contDiffOn)

private lemma jet_addCos (f : SmoothUnitInterval) (δ w : ℝ) (k : ℕ) (x : J) :
    jet (addCos f δ w) k x =
      jet f k x + δ * w ^ k * Real.cos (w * (x : ℝ) + (k : ℝ) * (Real.pi / 2)) := by
  let h : ℝ → ℝ := fun u => δ * Real.cos (w * u)
  have hh_smooth : ContDiff ℝ ∞ h :=
    (contDiff_const (c := δ)).mul
      (Real.contDiff_cos.comp ((contDiff_const (c := w)).mul contDiff_id))
  change iteratedDerivWithin k (extJ (addCos f δ w)) J (x : ℝ) = _
  have hcongr : EqOn (extJ (addCos f δ w)) (extJ f.toFun + h) J := fun u hu => by
    rw [IccExtend_of_mem zero_le_one _ hu]
    rfl
  rw [iteratedDerivWithin_congr hcongr x.2,
    iteratedDerivWithin_add x.2 uniqueDiffOn_Icc_zero_one
      ((f.contDiffOn x x.2).of_le (by simp)) ((hh_smooth.contDiffOn x x.2).of_le (by simp)),
    iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
      (hh_smooth.contDiffAt.of_le (by simp)) x.2]
  congr 1
  have hh_eq : h = fun u => δ * Real.cos (w * u + 0) := by
    ext u; simp [h]
  rw [hh_eq, iteratedDeriv_const_mul_field, iteratedDeriv_cos_affine w 0 k (x : ℝ), add_zero,
    mul_assoc]

/-- Each `(cauchyBoundedSet M)ᶜ` is dense in `SmoothUnitInterval`. -/
private lemma dense_compl_cauchyBoundedSet (M : ℕ) : Dense (cauchyBoundedSet M)ᶜ := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro f
  rw [mem_closure_iff_nhds]
  intro U hU
  -- Extract a basic neighborhood in the product topology on `ℕ → C(J, ℝ)`.
  rw [show (𝓝 f : Filter SmoothUnitInterval) = Filter.comap jet (𝓝 (jet f)) from
    (show IsInducing jet from ⟨rfl⟩).nhds_eq_comap f] at hU
  rcases hU with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi] at hV
  rcases hV with ⟨I, hI_fin, t, ht, hItV⟩
  -- Find `N : ℕ` larger than all indices in `I` and `ε > 0` smaller than all ball radii on `I`.
  have hball : ∀ k ∈ I, ∃ ε > 0, Metric.ball (jet f k) ε ⊆ t k := fun k hk =>
    Metric.mem_nhds_iff.mp (ht k)
  choose εf hεf_pos hεf_sub using hball
  let Ifin : Finset ℕ := hI_fin.toFinset
  let N : ℕ := Ifin.sup id
  let ε : ℝ := if hI : Ifin.Nonempty then
      Ifin.inf' hI (fun k => if hk : k ∈ Ifin then εf k (hI_fin.mem_toFinset.mp hk) else 1)
    else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hI
    · rw [Finset.lt_inf'_iff]
      intro k hk
      simp [hk, hεf_pos k (hI_fin.mem_toFinset.mp hk)]
    · exact zero_lt_one
  have hε_le : ∀ k (hk : k ∈ I), ε ≤ εf k hk := fun k hk => by
    have hk' : k ∈ Ifin := hI_fin.mem_toFinset.mpr hk
    dsimp only [ε]
    have hne : Ifin.Nonempty := ⟨k, hk'⟩
    simp only [hne, ↓reduceDIte]
    calc Ifin.inf' hne
          (fun j => if hj : j ∈ Ifin then εf j (hI_fin.mem_toFinset.mp hj) else 1)
        ≤ (if hk'' : k ∈ Ifin then εf k (hI_fin.mem_toFinset.mp hk'') else 1) :=
          Finset.inf'_le _ hk'
      _ = εf k hk := by simp [hk']
  -- Choose `n = N + 1` and a high frequency `w ≥ 1` so `addCos f δ w` escapes `cauchyBoundedSet M`.
  let n : ℕ := N + 1
  let B : ℝ := max ‖jet f n‖ ‖jet f (n + 1)‖
  let T : ℝ := max ((M : ℝ) * (n.factorial : ℝ) * (M : ℝ) ^ n)
    ((M : ℝ) * ((n + 1).factorial : ℝ) * (M : ℝ) ^ (n + 1))
  let w : ℝ := max 1 (4 * (B + T + 1) / ε)
  have hw_ge_one : 1 ≤ w := le_max_left _ _
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw_ge_one
  let δ : ℝ := (ε / 2) / w ^ N
  have hδ_pos : 0 < δ := by positivity
  let g : SmoothUnitInterval := addCos f δ w
  refine ⟨g, hVU (hItV fun k hk => hεf_sub k hk ?_), ?_⟩
  · -- Show `dist (jet g k) (jet f k) < εf k hk` for `k ∈ I`.
    rw [Metric.mem_ball, ContinuousMap.dist_lt_iff (hεf_pos k hk)]
    intro x
    rw [Real.dist_eq, jet_addCos, add_sub_cancel_left, abs_mul, abs_mul,
      abs_of_pos hδ_pos, abs_of_pos (pow_pos hw_pos k)]
    have hkN : k ≤ N := Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hk)
    have hpow : w ^ k ≤ w ^ N := pow_le_pow_right₀ hw_ge_one hkN
    have hcos : |Real.cos (w * (x : ℝ) + (k : ℝ) * (Real.pi / 2))| ≤ 1 := Real.abs_cos_le_one _
    have h1 : δ * w ^ k * |Real.cos (w * (x : ℝ) + (k : ℝ) * (Real.pi / 2))| ≤ δ * w ^ N := by
      calc δ * w ^ k * |Real.cos (w * (x : ℝ) + (k : ℝ) * (Real.pi / 2))|
          ≤ δ * w ^ k * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = δ * w ^ k := mul_one _
        _ ≤ δ * w ^ N := mul_le_mul_of_nonneg_left hpow hδ_pos.le
    have h2 : δ * w ^ N = ε / 2 := by
      dsimp only [δ]
      exact div_mul_cancel₀ (ε / 2) (pow_pos hw_pos N).ne'
    have h3 : ε ≤ εf k hk := hε_le k hk
    linarith
  · -- Show `g ∉ cauchyBoundedSet M`.
    rintro ⟨x, hx⟩
    set θ : ℝ := w * (x : ℝ) + (n : ℝ) * (Real.pi / 2)
    have hθ_next : w * (x : ℝ) + ((n + 1 : ℕ) : ℝ) * (Real.pi / 2) = θ + Real.pi / 2 := by
      dsimp only [θ]; push_cast; ring
    have hsq : (Real.cos θ) ^ 2 + (Real.cos (θ + Real.pi / 2)) ^ 2 = 1 := by
      rw [Real.cos_add_pi_div_two, neg_sq, Real.cos_sq_add_sin_sq]
    have hhalf : (1 / 2 : ℝ) ≤ |Real.cos θ| ∨ (1 / 2 : ℝ) ≤ |Real.cos (θ + Real.pi / 2)| := by
      by_contra h
      push Not at h
      have h1 : (Real.cos θ) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.cos θ)]) h.1
      have h2 : (Real.cos (θ + Real.pi / 2)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.cos (θ + Real.pi / 2))]) h.2
      linarith
    have hw_lb : 4 * (B + T + 1) / ε ≤ w := le_max_right _ _
    have hδw : B + T + 1 ≤ δ * w ^ n * (1 / 2) := by
      have hpow : δ * w ^ n = (ε / 2) * w := by
        dsimp only [δ, n]
        rw [pow_succ, ← mul_assoc, div_mul_cancel₀ (ε / 2) (pow_pos hw_pos N).ne']
      rw [hpow]
      have hmul := (div_le_iff₀ hε_pos).mp hw_lb
      linarith
    rcases hhalf with hc1 | hc2
    · have hfn : |jet f n x| ≤ B :=
        le_trans (ContinuousMap.norm_coe_le_norm (jet f n) x) (le_max_left _ _)
      have hgn : T + 1 ≤ |jet g n x| := by
        rw [jet_addCos]
        have htri : |δ * w ^ n * Real.cos θ| - |jet f n x| ≤
            |jet f n x + δ * w ^ n * Real.cos θ| := by
          have := abs_sub_abs_le_abs_add (δ * w ^ n * Real.cos θ) (jet f n x)
          rw [add_comm] at this
          linarith
        have hterm : δ * w ^ n * (1 / 2) ≤ |δ * w ^ n * Real.cos θ| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ_pos, abs_of_pos (pow_pos hw_pos n)]
          exact mul_le_mul_of_nonneg_left hc1 (by positivity)
        linarith
      have hT : (M : ℝ) * (n.factorial : ℝ) * (M : ℝ) ^ n ≤ T := le_max_left _ _
      linarith [hx n]
    · have hfn1 : |jet f (n + 1) x| ≤ B :=
        le_trans (ContinuousMap.norm_coe_le_norm (jet f (n + 1)) x) (le_max_right _ _)
      have hgn1 : T + 1 ≤ |jet g (n + 1) x| := by
        rw [jet_addCos, hθ_next]
        have htri : |δ * w ^ (n + 1) * Real.cos (θ + Real.pi / 2)| - |jet f (n + 1) x| ≤
            |jet f (n + 1) x + δ * w ^ (n + 1) * Real.cos (θ + Real.pi / 2)| := by
          have := abs_sub_abs_le_abs_add
            (δ * w ^ (n + 1) * Real.cos (θ + Real.pi / 2)) (jet f (n + 1) x)
          rw [add_comm (δ * w ^ (n + 1) * Real.cos (θ + Real.pi / 2))] at this
          linarith
        have hpow : w ^ n ≤ w ^ (n + 1) := pow_le_pow_right₀ hw_ge_one (Nat.le_succ n)
        have hterm : δ * w ^ n * (1 / 2) ≤ |δ * w ^ (n + 1) * Real.cos (θ + Real.pi / 2)| := by
          rw [abs_mul, abs_mul, abs_of_pos hδ_pos, abs_of_pos (pow_pos hw_pos (n + 1))]
          calc δ * w ^ n * (1 / 2)
              ≤ δ * w ^ (n + 1) * (1 / 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow hδ_pos.le) (by positivity)
            _ ≤ δ * w ^ (n + 1) * |Real.cos (θ + Real.pi / 2)| :=
                mul_le_mul_of_nonneg_left hc2 (by positivity)
        linarith
      have hT : (M : ℝ) * ((n + 1).factorial : ℝ) * (M : ℝ) ^ (n + 1) ≤ T := le_max_right _ _
      linarith [hx (n + 1)]

/-- In the topology of uniform convergence of every derivative on the closed unit interval,
there is a dense $G_\delta$ set of smooth real functions that are real analytic nowhere.
At either endpoint, analyticity means agreement with a power series on a relative neighborhood;
only containment of the dense $G_\delta$ in the nowhere-analytic class is asserted.

Source: F. Paulin, *Topologie, analyse et calcul différentiel*, §5.7, proof of Théorème 5.50,
pp. 176–177 (the interval category theorem of Morgenstern). -/
public theorem exists_dense_Gδ_nowhere_analytic :
    ∃ G : Set SmoothUnitInterval, Dense G ∧ IsGδ G ∧
      ∀ f ∈ G, ∀ x : Icc (0 : ℝ) 1,
        ¬ AnalyticWithinAt ℝ (IccExtend zero_le_one f.toFun) (Icc 0 1) x := by
  refine ⟨⋂ M : ℕ, (cauchyBoundedSet M)ᶜ, ?_, ?_, ?_⟩
  · exact dense_iInter_of_isOpen (fun M => (isClosed_cauchyBoundedSet M).isOpen_compl)
      dense_compl_cauchyBoundedSet
  · exact IsGδ.iInter_of_isOpen fun M => (isClosed_cauchyBoundedSet M).isOpen_compl
  · intro f hf x hx
    obtain ⟨M, hM⟩ := mem_cauchyBoundedSet_of_analyticWithinAt hx
    exact (mem_iInter.mp hf M) hM

end Real.SmoothUnitInterval
