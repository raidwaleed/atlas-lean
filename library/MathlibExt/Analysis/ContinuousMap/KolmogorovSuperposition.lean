/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

open scoped BoundedContinuousFunction unitInterval

@[expose] public section

/-- The space of inner-function families. -/
private abbrev ksPsi (n : ℕ) : Type := Fin (2 * n + 1) → Fin n → C(I, ℝ)

/-- Superposition operator: `x ↦ ∑ q, g q (∑ p, ψ q p (x p))`. -/
private noncomputable def kolmogorovSuperpose {n : ℕ} (ψ : ksPsi n) (g : Fin (2 * n + 1) → ℝ →ᵇ ℝ) :
    C(Fin n → I, ℝ) :=
  ⟨fun x => ∑ q, g q (∑ p, ψ q p (x p)), by fun_prop⟩

/-- For fixed outer `g`, superposition is continuous in `ψ`. -/
private lemma continuous_kolmogorovSuperpose_ψ {n : ℕ} (g : Fin (2 * n + 1) → ℝ →ᵇ ℝ) :
    Continuous fun ψ : ksPsi n => kolmogorovSuperpose ψ g :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simp only [kolmogorovSuperpose, Function.uncurry_def, ContinuousMap.coe_mk]
    fun_prop

/-- Good set of inner families for `f`: those `ψ` for which some `g` with `‖g q‖ ≤ ‖f‖` for every
`q` satisfies `‖(n + 1) • f - kolmogorovSuperpose ψ g‖ < (n + 1 / 2) * ‖f‖`. -/
private noncomputable def kolmogorovGoodSet {n : ℕ} (f : C(Fin n → I, ℝ)) : Set (ksPsi n) :=
  {ψ | ∃ g : Fin (2 * n + 1) → ℝ →ᵇ ℝ, (∀ q, ‖g q‖ ≤ ‖f‖) ∧
    ‖(n + 1 : ℝ) • f - kolmogorovSuperpose ψ g‖ < (n + 1 / 2) * ‖f‖}

/-- The good set is open. -/
private lemma isOpen_kolmogorovGoodSet {n : ℕ} (f : C(Fin n → I, ℝ)) :
    IsOpen (kolmogorovGoodSet f) := by
  simp only [kolmogorovGoodSet, Set.ofPred_exists, Set.ofPred_and]
  exact isOpen_iUnion fun g => isOpen_const.inter
    (isOpen_lt (continuous_const.sub (continuous_kolmogorovSuperpose_ψ g)).norm continuous_const)

/-- For `1 ≤ M` there is a continuous `s : ℝ → ℝ` with `|s w - w| ≤ 1` for every `w`, and with
`s w = ⌊w⌋ + 1` whenever `1 ≤ M * Int.fract w`. -/
private lemma exists_staircase {M : ℝ} (hM : 1 ≤ M) : ∃ s : C(ℝ, ℝ), (∀ w, |s w - w| ≤ 1) ∧
    ∀ w, 1 ≤ M * Int.fract w → s w = ⌊w⌋ + 1 := by
  refine ⟨⟨fun w => w + (min 1 (M * Int.fract w) - Int.fract w), continuous_id.add
    (ContinuousOn.comp_fract'' (f := fun x => min 1 (M * x) - x) (by fun_prop) (by simp [hM]))⟩,
    fun w => ?_, fun w hw => ?_⟩
  · rw [ContinuousMap.coe_mk, add_sub_cancel_left]
    exact abs_sub_le_of_nonneg_of_le (le_min zero_le_one (mul_nonneg (by linarith)
      (Int.fract_nonneg w))) (min_le_left _ _) (Int.fract_nonneg w) (Int.fract_lt_one w).le
  · rw [ContinuousMap.coe_mk, min_eq_left hw, Int.fract]
    ring

/-- For `0 < δ` there are `k : ℕ`, `b : I → Fin (2 * n + 1)` and, for each `q`, continuous maps
`e q : I → ℝ` and `r q : ℝ → I` such that `dist (r q (e q t)) t < δ` for all `q` and `t`, and
`e q t` is one of the integers `0, …, k - 1` whenever `q ≠ b t`. -/
private lemma exists_shifted_staircases (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (b : I → Fin (2 * n + 1)) (e : Fin (2 * n + 1) → C(I, ℝ))
      (r : Fin (2 * n + 1) → C(ℝ, I)), (∀ q t, dist (r q (e q t)) t < δ) ∧
      ∀ t, ∀ q ≠ b t, ∃ i : Fin k, e q t = i := by
  obtain ⟨s, hs, hs'⟩ := exists_staircase
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ 2 * n + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := (one_div_pos.2 hδ).trans hN
  -- the staircases `t ↦ s (N * t + a q)` differ by shifts that are multiples of `1 / (2 * n + 1)`
  let a (q : Fin (2 * n + 1)) : ℝ := 1 - q / (2 * n + 1)
  refine ⟨N + 3, fun t => Fin.ofNat _ ⌊(2 * n + 1) * (N * (t : ℝ))⌋₊,
    fun q => s.comp ⟨fun t => N * t + a q, by fun_prop⟩,
    fun q => ⟨fun y => Set.projIcc 0 1 zero_le_one ((y - a q) / N),
      continuous_projIcc.comp (by fun_prop)⟩, fun q t => ?_, fun t q hq => ?_⟩
  · have h := Set.abs_projIcc_sub_projIcc (zero_le_one' ℝ) (c := (s (N * t + a q) - a q) / N)
      (d := t)
    rw [Set.projIcc_val, show (s (N * t + a q) - a q) / N - t =
      (s (N * t + a q) - (N * t + a q)) / N by field_simp; ring, abs_div, abs_of_pos hN0] at h
    exact h.trans_lt ((div_le_div_of_nonneg_right (hs _) hN0.le).trans_lt
      ((one_div_lt hδ hN0).1 hN))
  · have ha : (2 * n + 1) * a q = 2 * n + 1 - q := by simp only [a]; field_simp
    have ha0 : 0 ≤ a q := sub_nonneg.2 ((div_le_one (by positivity)).2 (by exact_mod_cast q.2.le))
    have ht : 0 ≤ N * (t : ℝ) := mul_nonneg hN0.le t.2.1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℝ) = ⌊N * (t : ℝ) + a q⌋ :=
      ⟨_, natCast_floor_eq_intCast_floor (add_nonneg ht ha0)⟩
    have hmw := Int.floor_le (N * (t : ℝ) + a q)
    rw [← hm] at hmw
    have hmN : (m : ℝ) ≤ N + 1 := hmw.trans
      (add_le_add (mul_le_of_le_one_right hN0.le t.2.2) (sub_le_self _ (by positivity)))
    refine ⟨⟨m + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (by exact_mod_cast hmN))⟩,
      (hs' (N * t + a q) (not_lt.1 fun h => hq (Fin.ext ?_))).trans (by simp [hm])⟩
    -- if `(2 * n + 1) * Int.fract (N * t + a q) < 1`, then `q = b t`
    rw [Int.fract, ← hm] at h
    have h1 : ⌊(2 * n + 1) * (N * (t : ℝ))⌋₊ + (2 * n + 1) = (2 * n + 1) * m + q := by
      rw [← Nat.floor_add_natCast (by positivity), Nat.floor_eq_iff (by positivity)]
      push_cast
      constructor <;> nlinarith
    rw [Fin.val_ofNat, ← Nat.add_mod_right, h1, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]

/-- If `E` is injective and `q`, `j` range over finite types, then for all but finitely many `η`
every map `j ↦ A q j + η * E j` is injective. -/
private lemma finite_not_injective {Q J : Type*} [Finite Q] [Finite J] (A : Q → J → ℝ) {E : J → ℕ}
    (hE : Function.Injective E) :
    {η : ℝ | ∃ q, ¬ Function.Injective fun j => A q j + η * E j}.Finite := by
  refine (Set.finite_range fun x : Q × J × J =>
    (A x.1 x.2.2 - A x.1 x.2.1) / (E x.2.1 - E x.2.2)).subset ?_
  rintro η ⟨q, h⟩
  obtain ⟨j, j', h, hne⟩ := Function.not_injective_iff.1 h
  exact ⟨(q, j, j'), (eq_div_of_mul_eq (sub_ne_zero.2 (Nat.cast_injective.ne (hE.ne hne)))
    (by linarith)).symm⟩

/-- If `‖F - a q‖ ≤ ε` for every `q` that is not one of the `n` indices `b p`, and `‖a q‖ ≤ M` for
every `q`, then `‖(n + 1) * F - ∑ q, a q‖ ≤ (n + 1) * ε + n * M`. -/
private lemma norm_sub_sum_le_of_good {n : ℕ} (b : Fin n → Fin (2 * n + 1)) {M ε F : ℝ}
    {a : Fin (2 * n + 1) → ℝ} (hgood : ∀ q, (∀ p, q ≠ b p) → ‖F - a q‖ ≤ ε)
    (hbound : ∀ q, ‖a q‖ ≤ M) : ‖(n + 1) * F - ∑ q, a q‖ ≤ (n + 1) * ε + n * M := by
  obtain ⟨B, hB, hcard⟩ := Finset.exists_superset_card_eq (s := Finset.univ.image b) (n := n)
    (Finset.card_image_le.trans (by simp)) (by simp; omega)
  have hcard' : Bᶜ.card = n + 1 := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
  have h1 := norm_sum_le_of_le Bᶜ fun q hq => hgood q fun p h =>
    Finset.mem_compl.1 hq (hB (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ p)))
  have h2 := norm_sum_le_of_le B fun q _ => hbound q
  simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard, hcard', nsmul_eq_mul,
    Nat.cast_add_one] at h1 h2
  rw [← Finset.sum_compl_add_sum B a, ← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- The good set is dense for `f ≠ 0`. -/
private lemma dense_kolmogorovGoodSet {n : ℕ} {f : C(Fin n → I, ℝ)} (hf0 : f ≠ 0) :
    Dense (kolmogorovGoodSet f) := by
  have hM : 0 < ‖f‖ := norm_pos_iff.2 hf0
  refine Metric.dense_iff.2 fun ψ ε hε => ?_
  obtain ⟨δ₁, hδ₁, hf⟩ := f.uniform_continuity (‖f‖ / (4 * (n + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hψ⟩ :=
    ContinuousMap.uniform_continuity ⟨fun (t : I) q p => ψ q p t, by fun_prop⟩ ε hε
  obtain ⟨k, b, e, r, hr, he⟩ := exists_shifted_staircases n (lt_min hδ₁ hδ₂)
  -- if `e q (x p) = j p` for all `p`, the `q`-th inner sum of `Ψ η` at `x` depends only on `j`, and
  -- a small `η` can be chosen so that it determines `j`
  let Ψ (η : ℝ) : ksPsi n := fun q p => (ψ q p).comp ((r q).comp (e q)) + (η * k ^ (p : ℕ)) • e q
  have hΨ0 : Ψ 0 ∈ Metric.ball ψ ε := (dist_pi_lt_iff hε).2 fun q => (dist_pi_lt_iff hε).2 fun p =>
    (ContinuousMap.dist_lt_iff hε).2 fun t => by
      simpa [Ψ] using (dist_pi_lt_iff hε).1 ((dist_pi_lt_iff hε).1
        (hψ ((hr q t).trans_le (min_le_right _ _))) q) p
  obtain ⟨η, hη, hinj⟩ := (infinite_of_mem_nhds (0 : ℝ) ((Metric.isOpen_ball.preimage
    (by fun_prop : Continuous Ψ)).mem_nhds hΨ0)).exists_notMem_finite
    (finite_not_injective (fun q (j : Fin n → Fin k) => ∑ p, ψ q p (r q (j p)))
      (Fin.val_injective.comp finFunctionFinEquiv.injective))
  simp only [Set.mem_ofPred_eq, not_exists, not_not] at hinj
  -- by Tietze's theorem, `g q` can send the inner sum belonging to `j` to `f fun p => r q (j p)`
  choose g hgn hgv using fun q => (BoundedContinuousFunction.mkOfCompact
    ⟨fun j : Fin n → Fin k => f fun p => r q (j p), continuous_of_discreteTopology⟩)
      |>.exists_extension_norm_eq_of_isClosedEmbedding
        (continuous_of_discreteTopology.isClosedEmbedding (hinj q))
  replace hgn q : ‖g q‖ ≤ ‖f‖ := (hgn q).trans_le
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun j => f.norm_coe_le_norm _)
  -- at `x` the `q`-th summand is close to `f x` unless `q` is one of the `b (x p)`
  refine ⟨Ψ η, hη, g, hgn, (ContinuousMap.norm_lt_iff _ (by positivity)).2 fun x =>
    (norm_sub_sum_le_of_good (fun p => b (x p)) (F := f x) (ε := ‖f‖ / (4 * (n + 1)))
      (a := fun q => g q (∑ p, Ψ η q p (x p))) (fun q hq => ?_)
      fun q => ((g q).norm_coe_le_norm _).trans (hgn q)).trans_lt ?_⟩
  · choose j hj using fun p => he (x p) q (hq p)
    have h1 : ∑ p, Ψ η q p (x p) =
        ∑ p, ψ q p (r q (j p)) + η * (finFunctionFinEquiv j : ℕ) := by
      simp [Ψ, hj, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm]
    rw [h1, ← dist_eq_norm]
    refine (congrArg (dist (f x)) (congrFun (hgv q) j)).trans_le
      (hf ((dist_pi_lt_iff hδ₁).2 fun p => ?_)).le
    rw [← hj, dist_comm]
    exact (hr q (x p)).trans_le (min_le_left _ _)
  · field_simp
    linarith

/-- For some `0 ≤ ρ < 1` and one inner family `ψ`, every `f` has a `g` with `‖g q‖ ≤ 2 * ‖f‖` for
every `q` and `‖f - kolmogorovSuperpose ψ g‖ ≤ ρ * ‖f‖`. -/
private lemma exists_kolmogorov_inner_approx (n : ℕ) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ ψ : ksPsi n, ∀ f : C(Fin n → I, ℝ),
      ∃ g : Fin (2 * n + 1) → ℝ →ᵇ ℝ, (∀ q, ‖g q‖ ≤ 2 * ‖f‖) ∧
        ‖f - kolmogorovSuperpose ψ g‖ ≤ ρ * ‖f‖ := by
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between
    ((div_lt_one (by positivity)).2 (by linarith) : (n + 1 / 2) / (n + 1) < (1 : ℝ))
  -- by Baire's theorem some `ψ` is good for every nonzero member of a dense sequence `u`
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (α := C(Fin n → I, ℝ))
  obtain ⟨ψ, hψ⟩ := (dense_iInter_of_isOpen
    (fun k : {k // u k ≠ 0} => isOpen_kolmogorovGoodSet (u k))
    fun k => dense_kolmogorovGoodSet k.2).nonempty
  refine ⟨ρ, ⟨le_trans (by positivity) hρ.le, hρ1⟩, ψ, fun f => ?_⟩
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨0, by simp, by simp [show kolmogorovSuperpose ψ 0 = 0 by
      ext; simp [kolmogorovSuperpose]]⟩
  have hf0 := norm_pos_iff.2 hf
  have hρf := mul_lt_of_lt_one_left hf0 hρ1
  -- choose `u k` close to `(n + 1)⁻¹ • f`
  obtain ⟨k, hk⟩ := hu.exists_mem_open (isOpen_lt
    (f := fun h : C(Fin n → I, ℝ) => ‖f - (n + 1 : ℝ) • h‖ + (n + 1 / 2) * ‖h‖)
    (by fun_prop) (continuous_const (y := ρ * ‖f‖))) ⟨(n + 1 : ℝ)⁻¹ • f, by
      rw [Set.mem_ofPred_eq, smul_inv_smul₀ (by positivity), sub_self, norm_zero, zero_add,
        norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← mul_assoc]
      exact mul_lt_mul_of_pos_right hρ hf0⟩
  rw [Set.mem_ofPred_eq] at hk
  obtain ⟨g, hg, hug⟩ := Set.mem_iInter.1 hψ ⟨k, fun h => by
    rw [h, smul_zero, sub_zero, norm_zero] at hk
    linarith⟩
  refine ⟨g, fun q => (hg q).trans ?_, ?_⟩
  · linarith [norm_nonneg (f - (n + 1 : ℝ) • u k), mul_nonneg n.cast_nonneg (norm_nonneg (u k))]
  · linarith [norm_sub_le_norm_sub_add_norm_sub f ((n + 1 : ℝ) • u k) (kolmogorovSuperpose ψ g)]

/-- Iterating the one-step approximation yields an exact outer representation. -/
private lemma exists_kolmogorov_outer {n : ℕ} :
    ∃ ψ : ksPsi n, ∀ f : C(Fin n → I, ℝ), ∃ φ : Fin (2 * n + 1) → C(ℝ, ℝ),
      ∀ x, f x = ∑ q, φ q (∑ p, ψ q p (x p)) := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, ψ, hψ⟩ := exists_kolmogorov_inner_approx n
  choose g hg hfg using hψ
  refine ⟨ψ, fun f => ?_⟩
  let F (k : ℕ) : C(Fin n → I, ℝ) := (fun h => h - kolmogorovSuperpose ψ (g h))^[k] f
  have hFs k : F (k + 1) = F k - kolmogorovSuperpose ψ (g (F k)) :=
    Function.iterate_succ_apply' ..
  have hF k : ‖F k‖ ≤ ρ ^ k * ‖f‖ :=
    le_geom (u := fun k => ‖F k‖) hρ0 k fun k _ => by simpa only [hFs] using hfg (F k)
  have hgeo := (summable_geometric_of_lt_one hρ0 hρ1).mul_right ‖f‖
  have hs q : Summable fun k => g (F k) q := .of_norm_bounded (hgeo.mul_left 2) fun k =>
    (hg _ q).trans (mul_le_mul_of_nonneg_left (hF k) two_pos.le)
  refine ⟨fun q => (∑' k, g (F k) q).toContinuousMap, fun x => ?_⟩
  have h1 : HasSum (fun k => F k x - F (k + 1) x)
      (∑ q, (∑' k, g (F k) q) (∑ p, ψ q p (x p))) := by
    simp only [hFs, ContinuousMap.sub_apply, sub_sub_cancel]
    exact hasSum_sum fun q _ => (BoundedContinuousFunction.evalCLM ℝ _).hasSum (hs q).hasSum
  have h2 : Filter.Tendsto (fun K => F K x) .atTop (nhds 0) :=
    squeeze_zero_norm (fun K => ((F K).norm_coe_le_norm x).trans (hF K)) hgeo.tendsto_atTop_zero
  refine tendsto_nhds_unique ?_ h1.tendsto_sum_nat
  simp only [Finset.sum_range_sub' (fun k => F k x)]
  simpa [F] using h2.const_sub (f x)

section
namespace MathlibExt.Analysis.ContinuousMap.KolmogorovSuperpositionWanted

/-!
# Kolmogorov superposition theorem for `[0,1]^n`
-/

/--
**Kolmogorov superposition theorem.** Let $n \ge 2$. There are continuous functions
$\psi_{q,p} : [0,1] \to \mathbb{R}$ for $0 \le q \le 2n$ and $0 \le p < n$, depending only on
$n$, such that for every continuous function $f : [0,1]^n \to \mathbb{R}$ there are continuous
functions $\varphi_q : \mathbb{R} \to \mathbb{R}$ for $0 \le q \le 2n$ with
$f(x) = \sum_{q=0}^{2n} \varphi_q\left(\sum_{p=0}^{n-1} \psi_{q,p}(x_p)\right)$ for every
$x = (x_0, \dots, x_{n-1}) \in [0,1]^n$.

Proves `Wanted` entry `kolmogorov_superposition`.

Source: Kolmogorov superposition theorem, A. N. Kolmogorov, Dokl.
Akad. Nauk SSSR 114 (1957) 953–956, refined Arnold 1957; see Braun–Griebel, Acta Numer. 2009
review; Lean is n ≥ 2 exact cardinal Fin (2n+1) with inner ψ in C(Icc 0 1, ℝ) independent of f
and outer φ in C(ℝ, ℝ), compact-source specialization [0, 1]^n as Fin n → Icc.
-/
theorem kolmogorov_superposition
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (ψ : Fin (2 * n + 1) → Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)),
      ∀ (f : C(Fin n → Set.Icc (0 : ℝ) 1, ℝ)),
        ∃ (φ : Fin (2 * n + 1) → C(ℝ, ℝ)),
          ∀ (x : Fin n → Set.Icc (0 : ℝ) 1),
            f x = ∑ q : Fin (2 * n + 1), φ q (∑ p : Fin n, ψ q p (x p)) := by
  have _hn2 : 2 ≤ n := hn
  obtain ⟨ψ, hψ⟩ := exists_kolmogorov_outer (n := n)
  exact ⟨ψ, hψ⟩

end MathlibExt.Analysis.ContinuousMap.KolmogorovSuperpositionWanted
