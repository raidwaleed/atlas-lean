/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Order.Filter.Extr
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ARD-NMF (SignatureAnalyzer): monotone updates, the relevance update, and pruning

SignatureAnalyzer (Kim et al. 2016) extracts mutational signatures with the Bayesian NMF of
Tan and Févotte (2013): `V ≈ W H` with `W : F × K` and `H : K × N` nonnegative, the `k`-th
column of `W` and row of `H` sharing a relevance (scale) parameter `λ_k` with an inverse-gamma
prior `IG(a, b)`. With dispersion `φ > 0` and exponential (`ℓ₁`) priors, the negative log
posterior is (Tan–Févotte, Eq. 20)

`C(W, H, λ) = D_β(V | W H) / φ + ∑ k, (‖w_k‖₁ + ‖h_k‖₁ + b) / λ_k + c log λ_k + const`,

with `c = F + N + a + 1`. This file treats the Kullback–Leibler case `β = 1`
(`d(x | y) = x log (x / y) - x + y`), where the `ℓ₁`-ARD update of `H` is
`h_kn ← h_kn (∑_f w_fk v_fn / (W H)_fn) / (∑_f w_fk + φ / λ_k)` (Tan–Févotte, Eq. 32 and
Algorithm 2, `γ(1) = 1`); the `W` update is the same after transposition.

## Main results

* `objectiveH_updateH_le`: the `H` update does not increase the `H`-dependent part
  `D_1(V | W H) / φ + ∑_{k,n} h_kn / λ_k` of `C` (majorization–minimization).
* `objectiveW_updateW_le`: the same for the `W` update.
* `relevance_isMinOn`: the relevance update `λ_k = (‖w_k‖₁ + ‖h_k‖₁ + b) / c` (Eq. 33)
  minimizes `λ ↦ A / λ + c log λ` over `λ > 0`, uniquely (`relevance_unique`).
* `relevance_eq_floor_iff`: `λ_k ≥ b / c`, with equality exactly when the `k`-th column of `W`
  and row of `H` vanish (the pruned components of Tan–Févotte §IV-D).
* `updateH_eq_zero`, `updateW_eq_zero`: the multiplicative updates keep a zero entry at zero,
  so a pruned component stays pruned.

Out of scope: `β ≠ 1`, the half-normal (`ℓ₂`) prior, convergence of the iterates, and the
choice of `b`. The step lemmas assume strictly positive current factors; an update can create
zero entries, so chaining them along a full run needs that positivity re-established (or the
zero entries pruned) at each step.

## References

* V. Y. F. Tan, C. Févotte, *Automatic relevance determination in nonnegative matrix
  factorization with the β-divergence*, IEEE Trans. Pattern Anal. Mach. Intell. 35 (2013),
  1592–1605 (Eqs. 20, 32, 33, Algorithm 2).
* J. Kim et al., *Somatic ERCC2 mutations are associated with a distinct genomic signature in
  urothelial tumors*, Nat. Genet. 48 (2016), 600–606 (SignatureAnalyzer).
* D. D. Lee, H. S. Seung, *Algorithms for non-negative matrix factorization*, NIPS 13 (2001)
  (the KL auxiliary function).
-/

@[expose] public section

namespace Cslib.Bioinformatics.MutationalSignatures.ARDNMF

variable {F K N : Type*} [Fintype F] [Fintype K] [Fintype N]

/-- The Kullback–Leibler `β = 1` divergence `d(x | y) = x log (x / y) - x + y` (Tan–Févotte,
Eq. 4). With Mathlib's `0 * log _ = 0` it gives `d(0 | y) = y`, the correct value; `y > 0` is
needed when `x > 0`. -/
noncomputable def klDiv (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

/-- The reconstruction `(W H)_fn = ∑_k w_fk h_kn`. -/
def recon (W : F → K → ℝ) (H : K → N → ℝ) (f : F) (n : N) : ℝ := ∑ k, W f k * H k n

/-- The data-fit term `D_1(V | W H) = ∑_{f,n} d(v_fn | (W H)_fn)`. -/
noncomputable def dataFit (V : F → N → ℝ) (W : F → K → ℝ) (H : K → N → ℝ) : ℝ :=
  ∑ f, ∑ n, klDiv (V f n) (recon W H f n)

/-- The `H`-dependent part `D_1(V | W H) / φ + ∑_{k,n} h_kn / λ_k` of the `ℓ₁`-ARD objective
(Tan–Févotte, Eq. 20, `β = 1`). -/
noncomputable def objectiveH (φ : ℝ) (V : F → N → ℝ) (W : F → K → ℝ) (lam : K → ℝ)
    (H : K → N → ℝ) : ℝ :=
  dataFit V W H / φ + ∑ k, ∑ n, H k n / lam k

/-- The `ℓ₁`-ARD multiplicative update of `H` for `β = 1` (Tan–Févotte, Eq. 32, Algorithm 2):
`h_kn ← h_kn (∑_f w_fk v_fn / (W H)_fn) / (∑_f w_fk + φ / λ_k)`. -/
noncomputable def updateH (φ : ℝ) (V : F → N → ℝ) (W : F → K → ℝ) (lam : K → ℝ)
    (H : K → N → ℝ) (k : K) (n : N) : ℝ :=
  H k n * (∑ f, W f k * V f n / recon W H f n) / (∑ f, W f k + φ / lam k)

private theorem scalar_update {p d : ℝ} (hp : 0 ≤ p) (hd : 0 < d) :
    d * (p / d - 1) - p * Real.log (p / d) ≤ 0 := by
  have h := mul_nonneg hd.le (InformationTheory.klFun_nonneg (div_nonneg hp hd.le))
  rw [InformationTheory.klFun, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h
  rw [mul_sub, mul_div_cancel₀ _ hd.ne']
  linarith

private theorem kl_majorize {ι : Type*} [Fintype ι] (a r : ι → ℝ) {v : ℝ}
    (hv : 0 ≤ v) (ha : ∀ i, 0 ≤ a i) (hy : 0 < ∑ i, a i)
    (hs : ∀ i, 0 < v → 0 < a i → 0 < r i) :
    (v * Real.log (v / (∑ i, a i * r i)) - v + ∑ i, a i * r i) -
      (v * Real.log (v / (∑ i, a i)) - v + ∑ i, a i) ≤
      ∑ i, (a i * (r i - 1) - a i * Real.log (r i) / (∑ j, a j) * v) := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rcases hv.eq_or_lt with h | h
  · simp [← h]
  · -- Only positive weights require a positive argument of the logarithm.
    let s := Finset.univ.filter fun i => a i ≠ 0
    have hpos : 0 < ∑ i ∈ s, a i := by simpa only [s, Finset.sum_filter_ne_zero] using hy
    have hmem : ∀ i ∈ s, 0 < r i := fun i hi =>
      hs i h ((ha i).lt_of_ne (Finset.mem_filter.mp hi).2.symm)
    have hmean (g : ι → ℝ) : s.centerMass a g = (∑ i, a i * g i) / ∑ i, a i :=
      (Finset.centerMass_filter_ne_zero (t := Finset.univ) (w := a) g).trans (inv_mul_eq_div _ _)
    have hz : 0 < s.centerMass a r :=
      (convex_Ioi (0 : ℝ)).centerMass_mem (fun i _ => ha i) hpos hmem
    have hlog := strictConcaveOn_log_Ioi.concaveOn.le_map_centerMass (p := r)
      (fun i _ => ha i) hpos hmem
    rw [hmean, div_pos_iff_of_pos_right hy] at hz
    simp only [hmean, Function.comp_apply, Real.log_div hz.ne' hy.ne'] at hlog
    rw [Real.log_div h.ne' hz.ne', Real.log_div h.ne' hy.ne']
    linarith only [mul_le_mul_of_nonneg_left hlog hv]

private theorem column_descent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : ℝ} (v : ι → ℝ) (w : ι → κ → ℝ) (lam h : κ → ℝ)
    (hφ : 0 < φ) (hlam : ∀ k, 0 < lam k) (hv : ∀ f, 0 ≤ v f)
    (hw : ∀ f k, 0 ≤ w f k) (hh : ∀ k, 0 < h k)
    (hy : ∀ f, 0 < ∑ k, w f k * h k) :
    let u := fun k => h k * (∑ f, w f k * v f / (∑ j, w f j * h j)) /
      (∑ f, w f k + φ / lam k)
    (∑ f, klDiv (v f) (∑ k, w f k * u k)) + φ * ∑ k, u k / lam k ≤
      (∑ f, klDiv (v f) (∑ k, w f k * h k)) + φ * ∑ k, h k / lam k := by
  intro u
  let y := fun f => ∑ k, w f k * h k
  let p := fun k => ∑ f, w f k * v f / y f
  let d := fun k => ∑ f, w f k + φ / lam k
  let r := fun k => p k / d k
  have hu (k) : u k = h k * r k := mul_div_assoc _ _ _
  have hterm (k f) : 0 ≤ w f k * v f / y f :=
    div_nonneg (mul_nonneg (hw f k) (hv f)) (hy f).le
  have hp : ∀ k, 0 ≤ p k := fun k => Finset.sum_nonneg fun f _ => hterm k f
  have hd : ∀ k, 0 < d k := fun k =>
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun f _ => hw f k)
      (div_pos hφ (hlam k))
  have hs : ∀ f k, 0 < v f → 0 < w f k * h k → 0 < r k := by
    intro f k hvf hwk
    refine div_pos ((Finset.sum_pos_iff_of_nonneg fun i _ => hterm k i).2
      ⟨f, Finset.mem_univ f, ?_⟩) (hd k)
    exact div_pos (mul_pos ((mul_pos_iff_of_pos_right (hh k)).mp hwk) hvf) (hy f)
  -- Sum the row bounds, collecting the coefficient of each update ratio.
  have hbound :
      (∑ f, klDiv (v f) (∑ k, w f k * h k * r k)) - (∑ f, klDiv (v f) (y f)) ≤
        ∑ k, ((∑ f, w f k) * (r k - 1) - p k * Real.log (r k)) * h k := by
    simp only [p, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Fintype.sum_mono fun f => ?_
    refine (kl_majorize (fun k => w f k * h k) r (hv f)
      (fun k => mul_nonneg (hw f k) (hh k).le) (hy f) (hs f)).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [y]
    ring
  -- Adding the penalty completes the denominator d in each scalar bound.
  simp only [hu, mul_assoc] at hbound ⊢
  rw [← sub_nonpos, add_sub_add_comm, ← mul_sub]
  refine (add_le_add_left hbound _).trans ?_
  rw [mul_comm φ, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun k _ => ?_
  calc
    _ = h k * (d k * (r k - 1) - p k * Real.log (r k)) := by dsimp [d]; ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hh k).le (scalar_update (hp k) (hd k))

/-- **The `H` update is monotone** (Tan–Févotte 2013, §IV-B, `β = 1`): it does not increase
`D_1(V | W H) / φ + ∑ h_kn / λ_k`, for `φ > 0`, `λ > 0`, `V ≥ 0`, `W ≥ 0` with no zero row, and
`H > 0` entrywise. -/
theorem objectiveH_updateH_le {φ : ℝ} {V : F → N → ℝ} {W : F → K → ℝ} {lam : K → ℝ}
    {H : K → N → ℝ} (hφ : 0 < φ) (hlam : ∀ k, 0 < lam k) (hV : ∀ f n, 0 ≤ V f n)
    (hW : ∀ f k, 0 ≤ W f k) (hWrow : ∀ f, ∃ k, 0 < W f k) (hH : ∀ k n, 0 < H k n) :
    objectiveH φ V W lam (updateH φ V W lam H) ≤ objectiveH φ V W lam H := by
  classical
  have hy : ∀ f n, 0 < recon W H f n := by
    intro f n
    obtain ⟨k, hk⟩ := hWrow f
    exact (mul_pos hk (hH k n)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hW f j) (hH j n).le)
        (Finset.mem_univ k))
  have hn : ∀ n,
      (∑ f, klDiv (V f n) (recon W (updateH φ V W lam H) f n)) +
        φ * ∑ k, updateH φ V W lam H k n / lam k ≤
      (∑ f, klDiv (V f n) (recon W H f n)) + φ * ∑ k, H k n / lam k := by
    intro n
    exact column_descent (fun f => V f n) W lam (fun k => H k n)
      hφ hlam (fun f => hV f n) hW (fun k => hH k n) (fun f => hy f n)
  have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) => hn n
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm (f := fun n f => klDiv (V f n)
      (recon W (updateH φ V W lam H) f n)),
    Finset.sum_comm (f := fun n f => klDiv (V f n) (recon W H f n)),
    Finset.sum_comm (f := fun n k => updateH φ V W lam H k n / lam k),
    Finset.sum_comm (f := fun n k => H k n / lam k)] at hsum
  have hscaled : φ * objectiveH φ V W lam (updateH φ V W lam H) ≤
      φ * objectiveH φ V W lam H := by
    simpa only [objectiveH, dataFit, mul_add, mul_div_cancel₀ _ hφ.ne'] using hsum
  nlinarith

/-- The `W`-dependent part `D_1(V | W H) / φ + ∑_{f,k} w_fk / λ_k` of the `ℓ₁`-ARD objective
(Tan–Févotte, Eq. 20, `β = 1`). -/
noncomputable def objectiveW (φ : ℝ) (V : F → N → ℝ) (H : K → N → ℝ) (lam : K → ℝ)
    (W : F → K → ℝ) : ℝ :=
  dataFit V W H / φ + ∑ k, ∑ f, W f k / lam k

/-- The `ℓ₁`-ARD multiplicative update of `W` for `β = 1` (Tan–Févotte, Algorithm 2):
`w_fk ← w_fk (∑_n v_fn h_kn / (W H)_fn) / (∑_n h_kn + φ / λ_k)`. -/
noncomputable def updateW (φ : ℝ) (V : F → N → ℝ) (H : K → N → ℝ) (lam : K → ℝ)
    (W : F → K → ℝ) (f : F) (k : K) : ℝ :=
  W f k * (∑ n, V f n * H k n / recon W H f n) / (∑ n, H k n + φ / lam k)

/-- **The `W` update is monotone**: it does not increase
`D_1(V | W H) / φ + ∑ w_fk / λ_k`, for `φ > 0`, `λ > 0`, `V ≥ 0`, `H ≥ 0` with no zero column,
and `W > 0` entrywise (the transpose of `objectiveH_updateH_le`). -/
theorem objectiveW_updateW_le {φ : ℝ} {V : F → N → ℝ} {H : K → N → ℝ} {lam : K → ℝ}
    {W : F → K → ℝ} (hφ : 0 < φ) (hlam : ∀ k, 0 < lam k) (hV : ∀ f n, 0 ≤ V f n)
    (hH : ∀ k n, 0 ≤ H k n) (hHcol : ∀ n, ∃ k, 0 < H k n) (hW : ∀ f k, 0 < W f k) :
    objectiveW φ V H lam (updateW φ V H lam W) ≤ objectiveW φ V H lam W := by
  have key := objectiveH_updateH_le (F := N) (N := F) (V := fun n f => V f n)
    (W := fun n k => H k n) (lam := lam) (H := fun k f => W f k) hφ hlam
    (fun n f => hV f n) (fun n k => hH k n) hHcol (fun k f => hW f k)
  have swap (g : N → F → ℝ) : ∑ n, ∑ f, g n f = ∑ f, ∑ n, g n f := Finset.sum_comm
  simpa only [objectiveH, objectiveW, dataFit, swap, updateH, updateW, recon, mul_comm] using key

/-- The relevance update `λ_k = (‖w_k‖₁ + ‖h_k‖₁ + b) / c` (Tan–Févotte, Eq. 33, `ℓ₁` prior;
`c = F + N + a + 1`). -/
noncomputable def relevance (W : F → K → ℝ) (H : K → N → ℝ) (b c : ℝ) (k : K) : ℝ :=
  (∑ f, W f k + ∑ n, H k n + b) / c

/-- The gap between the objective `λ ↦ A / λ + c log λ` at `λ = l` and at `λ = A / c` equals
`c (u - 1 - log u)` with `u = (A / c) / l`, for `A, c, l > 0`. -/
private lemma relevance_gap {A c l : ℝ} (hA : 0 < A) (hc : 0 < c) (hl : 0 < l) :
    (A / l + c * Real.log l) - (A / (A / c) + c * Real.log (A / c)) =
      c * (A / c / l - 1 - Real.log (A / c / l)) := by
  rw [Real.log_div (div_pos hA hc).ne' hl.ne']
  field_simp
  ring

/-- **The relevance update is the exact minimizer** (Tan–Févotte, §IV-C): for `A > 0` and
`c > 0`, `λ ↦ A / λ + c log λ` attains its minimum over `λ > 0` at `λ = A / c`. -/
theorem relevance_isMinOn {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    IsMinOn (fun l => A / l + c * Real.log l) (Set.Ioi 0) (A / c) := by
  intro l hl
  have hl : 0 < l := hl
  have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hA hc) hl)
  change A / (A / c) + c * Real.log (A / c) ≤ A / l + c * Real.log l
  linarith [relevance_gap hA hc hl, mul_nonneg hc.le (sub_nonneg.2 hlog)]

/-- **The minimizer is unique**: if `λ > 0` does as well as `A / c`, then `λ = A / c`. -/
theorem relevance_unique {A c l : ℝ} (hA : 0 < A) (hc : 0 < c) (hl : 0 < l)
    (h : A / l + c * Real.log l ≤ A / (A / c) + c * Real.log (A / c)) : l = A / c := by
  by_contra hne
  have hu : 0 < A / c / l := div_pos (div_pos hA hc) hl
  have hu1 : A / c / l ≠ 1 := by
    intro h1
    exact hne ((div_eq_one_iff_eq hl.ne').1 h1).symm
  have hlog := Real.log_lt_sub_one_of_pos hu hu1
  linarith [relevance_gap hA hc hl, mul_pos hc (sub_pos.2 hlog)]

omit [Fintype K] in
/-- The relevance never falls below its floor `b / c` (`W, H ≥ 0`, `c > 0`). -/
theorem div_le_relevance {W : F → K → ℝ} {H : K → N → ℝ} {b c : ℝ} (hc : 0 < c)
    (hW : ∀ f k, 0 ≤ W f k) (hH : ∀ k n, 0 ≤ H k n) (k : K) :
    b / c ≤ relevance W H b c k := by
  unfold relevance
  have h1 : 0 ≤ ∑ f, W f k := Finset.sum_nonneg fun f _ => hW f k
  have h2 : 0 ≤ ∑ n, H k n := Finset.sum_nonneg fun n _ => hH k n
  exact div_le_div_of_nonneg_right (by linarith) hc.le

omit [Fintype K] in
/-- **Pruning** (Tan–Févotte, §IV-D): the relevance equals its floor `b / c` exactly when the
`k`-th column of `W` and the `k`-th row of `H` are zero (`W, H ≥ 0`, `c > 0`). -/
theorem relevance_eq_floor_iff {W : F → K → ℝ} {H : K → N → ℝ} {b c : ℝ} (hc : 0 < c)
    (hW : ∀ f k, 0 ≤ W f k) (hH : ∀ k n, 0 ≤ H k n) (k : K) :
    relevance W H b c k = b / c ↔ (∀ f, W f k = 0) ∧ ∀ n, H k n = 0 := by
  unfold relevance
  have h1 : 0 ≤ ∑ f, W f k := Finset.sum_nonneg fun f _ => hW f k
  have h2 : 0 ≤ ∑ n, H k n := Finset.sum_nonneg fun n _ => hH k n
  rw [div_left_inj₀ hc.ne', add_eq_right, add_eq_zero_iff_of_nonneg h1 h2,
    Finset.sum_eq_zero_iff_of_nonneg (fun f _ => hW f k),
    Finset.sum_eq_zero_iff_of_nonneg (fun n _ => hH k n)]
  simp

omit [Fintype N] in
/-- **A pruned entry stays pruned**: the multiplicative update maps a zero entry of `H` to
zero. -/
theorem updateH_eq_zero (φ : ℝ) (V : F → N → ℝ) (W : F → K → ℝ) (lam : K → ℝ)
    {H : K → N → ℝ} {k : K} {n : N} (h : H k n = 0) : updateH φ V W lam H k n = 0 := by
  simp [updateH, h]

omit [Fintype F] in
/-- **A pruned entry stays pruned**: the multiplicative update maps a zero entry of `W` to
zero. -/
theorem updateW_eq_zero (φ : ℝ) (V : F → N → ℝ) (H : K → N → ℝ) (lam : K → ℝ)
    {W : F → K → ℝ} {f : F} {k : K} (h : W f k = 0) : updateW φ V H lam W f k = 0 := by
  simp [updateW, h]

end Cslib.Bioinformatics.MutationalSignatures.ARDNMF
