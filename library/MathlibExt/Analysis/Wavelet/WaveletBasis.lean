/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import MathlibExt.Analysis.Wavelet.ScalingFunction

/-!
# Scaling functions and wavelet bases of multiresolution approximations

The two main constructions of S. Mallat, *Multiresolution approximations and wavelet orthonormal
bases of `L²(ℝ)`*, Trans. Amer. Math. Soc. 315 (1989), 69–87, for a multiresolution
approximation `(V_j)` in the sense of
`MathlibExt.Analysis.Wavelet.Multiresolution.IsMultiresolutionApproximation`:

* Section 2: there is a scaling function `φ` whose integer translates form an orthonormal basis
  of `V_0` (and then, by property (3), `√(2^j) φ(2^j x - k)` is an orthonormal basis of `V_j`);
* Section 4: there is a wavelet `ψ` such that `√(2^j) ψ(2^j x - k)`, `(j, k) ∈ ℤ²`, is an
  orthonormal basis of `L²(ℝ)`.

The scaling function is supplied by `MathlibExt.Analysis.Wavelet.ScalingFunction`. The wavelet
construction using the filter `H` and the conjugate filter `G(ω) = e^{-iω} conj(H(ω + π))`
is proved here: the scaling function supplies low-pass coefficients in `ℓ²(ℤ)`, the conjugate
mirror filter supplies a high-pass sequence, and the two even-translate families form an
orthonormal basis of the scale-one space, which dilations transport to every scale.
Both statements assert existence.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace MathlibExt.Analysis.Wavelet.MultiresolutionWanted

open MathlibExt.Analysis.Wavelet.Multiresolution

noncomputable section

local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### The isometries `f ↦ √(2^j) f(2^j x - b)` of `L²(ℝ)` -/

/-- For `j : ℤ` and `b : ℝ`, Lebesgue measure is `2^j` times its image under `x ↦ 2^j x - b`. -/
private lemma smul_map_affine (j : ℤ) (b : ℝ) : ENNReal.ofReal ((2 : ℝ) ^ j) •
    (volume : Measure ℝ).map (fun x => (2 : ℝ) ^ j * x - b) = volume := by
  have h := Real.smul_map_volume_mul_left (by positivity : (2 : ℝ) ^ j ≠ 0)
  rw [abs_of_pos (by positivity)] at h
  rw [show (fun x => (2 : ℝ) ^ j * x - b) = (· - b) ∘ ((2 : ℝ) ^ j * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_smul _ (by fun_prop), h,
    (measurePreserving_sub_right volume b).map_eq]

private lemma map_affine_absolutelyContinuous (j : ℤ) (b : ℝ) :
    (volume : Measure ℝ).map (fun x => (2 : ℝ) ^ j * x - b) ≪ volume := by
  conv_rhs => rw [← smul_map_affine j b]
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- For `j : ℤ` and `b : ℝ`, composing with `x ↦ 2^j x - b` preserves almost-everywhere equality
for Lebesgue measure. -/
private lemma ae_affine {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (j : ℤ) (b : ℝ) :
    (fun x => f ((2 : ℝ) ^ j * x - b)) =ᵐ[volume] fun x => g ((2 : ℝ) ^ j * x - b) :=
  QuasiMeasurePreserving.ae_eq_comp ⟨by fun_prop, map_affine_absolutelyContinuous j b⟩ h

/-- For `j : ℤ`, `b : ℝ` and an almost everywhere strongly measurable `f : ℝ → ℂ`, the function
`x ↦ √(2^j) f(2^j x - b)` has the same `L²` seminorm as `f` for Lebesgue measure. -/
private lemma eLpNorm_affine {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) (j : ℤ) (b : ℝ) :
    eLpNorm (fun x => ((√((2 : ℝ) ^ j) : ℝ) : ℂ) * f ((2 : ℝ) ^ j * x - b)) 2 volume =
      eLpNorm f 2 volume := by
  have h := hf.mono_ac (map_affine_absolutelyContinuous j b)
  conv_rhs => rw [← smul_map_affine j b, eLpNorm_smul_measure_of_ne_top (by simp) _ _ h,
    eLpNorm_map_measure h (by fun_prop), smul_eq_mul]
  refine (eLpNorm_const_smul ((√((2 : ℝ) ^ j) : ℝ) : ℂ) (f ∘ fun x => (2 : ℝ) ^ j * x - b) 2
    volume).trans (congrArg (· * _) ?_)
  rw [← ofReal_norm, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_pos (by positivity), show (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 by simp,
    Real.sqrt_eq_rpow]

private lemma memLp_affine (f : L²) (j : ℤ) (b : ℝ) :
    MemLp (fun x => ((√((2 : ℝ) ^ j) : ℝ) : ℂ) * f ((2 : ℝ) ^ j * x - b)) 2 volume :=
  ((MeasureTheory.memLp_iff_eLpNorm_of_ne_zero (by first | assumption | norm_num | simp | positivity | exact ENNReal.top_ne_zero | (exact ne_of_gt (by positivity)) | (exact (zero_lt_one.trans_le (by assumption)).ne') | (exact (zero_lt_one.trans_le Fact.out).ne'))).2 ((eLpNorm_affine (Lp.aestronglyMeasurable f) j b).trans_lt (Lp.eLpNorm_lt_top f)))

/-- For `j : ℤ` and `b : ℝ`, the linear isometry `f ↦ √(2^j) f(2^j x - b)` of `L²(ℝ)`. -/
private def dilTrans (j : ℤ) (b : ℝ) : L² →ₗᵢ[ℂ] L² where
  toFun f := (memLp_affine f j b).toLp _
  map_add' f g := by
    ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
    filter_upwards [ae_affine (Lp.coeFn_add f g) j b] with x hx
    rw [hx]
    exact mul_add _ _ _
  map_smul' c f := by
    ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
    filter_upwards [ae_affine (Lp.coeFn_smul c f) j b] with x hx
    rw [hx]
    exact mul_left_comm _ _ _
  norm_map' f := by
    change ‖(memLp_affine f j b).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_affine (Lp.aestronglyMeasurable f), Lp.norm_def]

private lemma dilTrans_ae (j : ℤ) (b : ℝ) (f : L²) : ⇑(dilTrans j b f) =ᵐ[volume]
    fun x => ((√((2 : ℝ) ^ j) : ℝ) : ℂ) * f ((2 : ℝ) ^ j * x - b) :=
  (memLp_affine f j b).coeFn_toLp

/-- The composition law: `dilTrans j b` after `dilTrans j' b'` is `dilTrans J B`, where
`J = j + j'` and `B = 2^j' b + b'`. -/
private lemma dilTrans_comp {j j' J : ℤ} {b b' B : ℝ} (hJ : j + j' = J) (hB : 2 ^ j' * b + b' = B)
    (f : L²) : dilTrans j b (dilTrans j' b' f) = dilTrans J B f := by
  subst hJ hB
  apply Lp.ext
  filter_upwards [dilTrans_ae j b (dilTrans j' b' f), ae_affine (dilTrans_ae j' b' f) j b,
    dilTrans_ae (j + j') (2 ^ j' * b + b') f] with x h1 h2 h3
  rw [h1, h2, h3, zpow_add₀ two_ne_zero, Real.sqrt_mul (by positivity), Complex.ofReal_mul,
    mul_assoc]
  congr 3
  ring

private lemma dilTrans_zero (f : L²) : dilTrans 0 0 f = f := by
  apply Lp.ext
  filter_upwards [dilTrans_ae 0 0 f] with x hx
  simp [hx]

private lemma dilTrans_dilTrans (j : ℤ) (b : ℝ) (f : L²) :
    dilTrans j 0 (dilTrans 0 b f) = dilTrans j b f :=
  dilTrans_comp (add_zero j) (by simp) f

/-- If `j + J = j'` and `2^J b + B = b'`, then the inner product of `dilTrans j' b' f` and
`dilTrans j b g` is that of `dilTrans J B f` and `g`, for all `f, g ∈ L²(ℝ)`. -/
private lemma inner_dilTrans {j j' J : ℤ} {b b' B : ℝ} (hJ : j + J = j') (hB : 2 ^ J * b + B = b')
    (f g : L²) : ⟪dilTrans j' b' f, dilTrans j b g⟫_ℂ = ⟪dilTrans J B f, g⟫_ℂ := by
  rw [← dilTrans_comp hJ hB, LinearIsometry.inner_map_map]

private lemma orthonormal_dilTrans {f : L²} (hf : Orthonormal ℂ fun k : ℤ => dilTrans 0 k f)
    (j : ℤ) : Orthonormal ℂ fun k : ℤ => dilTrans j k f := by
  simpa only [Function.comp_def, dilTrans_dilTrans] using hf.comp_linearIsometry (dilTrans j 0)

/-! ### The conjugate mirror filter -/

section Hilbert

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A vector orthogonal to every element of a Hilbert basis of a complex inner product space is
zero. -/
private lemma eq_zero_of_forall_inner (b : HilbertBasis ι ℂ H) {x : H}
    (h : ∀ i, ⟪b i, x⟫_ℂ = 0) : x = 0 :=
  b.repr.injective (lp.ext (funext fun i => by rw [map_zero, b.repr_apply_apply, h]; rfl))

/-- The equality case of Bessel's inequality: if `v` is an orthonormal family in a complex inner
product space, `∑ i, |⟪v i, e⟫|² = ‖e‖²`, and `x` is orthogonal to every `v i`, then `x` is
orthogonal to `e`. -/
private lemma inner_eq_zero_of_tsum_eq {v : ι → H} (hv : Orthonormal ℂ v) {x e : H}
    (hx : ∀ i, ⟪v i, x⟫_ℂ = 0) (he : ∑' i, ‖⟪v i, e⟫_ℂ‖ ^ 2 = ‖e‖ ^ 2) : ⟪x, e⟫_ℂ = 0 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := (ℂ ∙ x).exists_add_mem_mem_orthogonal e
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
  have h := hv.tsum_inner_products_le q
  simp only [inner_add_right, inner_smul_right, hx, mul_zero, zero_add] at he
  rw [he, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (hq _ hp),
    add_le_iff_nonpos_left] at h
  rw [norm_eq_zero.1 (mul_self_eq_zero.1 (h.antisymm (mul_self_nonneg _))), zero_add]
  exact hq x (Submodule.mem_span_singleton_self x)

/-- **The conjugate mirror filter.** Let `β` be a Hilbert basis, indexed by `ℤ`, of a complex
Hilbert space `H`, let the maps `T k : H → H`, `k ∈ ℤ`, shift coefficients by `2 k`, that is
`⟪β i, T k v⟫ = ⟪β (i - 2 k), v⟫` for all `i` and `v`, and let `φ : H` be such that the vectors
`T k φ`, `k ∈ ℤ`, are orthonormal. Then there is `ψ : H` such that the vectors `T k φ` and `T k ψ`,
`k ∈ ℤ`, together form a Hilbert basis of `H`. With `c[m] = ⟪β m, φ⟫`, the proof takes the `ψ` with
coefficients `d[m] = (-1)^(1 - m) conj(c[1 - m])`, Mallat's equation (69) in the time domain. -/
private lemma exists_conjugate_mirror [CompleteSpace H] (β : HilbertBasis ℤ ℂ H) (T : ℤ → H → H)
    (hT : ∀ k i v, ⟪β i, T k v⟫_ℂ = ⟪β (i - 2 * k), v⟫_ℂ) {φ : H}
    (hφ : Orthonormal ℂ fun k => T k φ) :
    ∃ (ψ : H) (b : HilbertBasis (ℤ ⊕ ℤ) ℂ H), ⇑b = Sum.elim (fun k => T k φ) fun k => T k ψ := by
  let c : ℤ → ℂ := fun i => ⟪β i, φ⟫_ℂ
  have hin : ∀ x y : H, ⟪x, y⟫_ℂ = ∑' i, conj ⟪β i, x⟫_ℂ * ⟪β i, y⟫_ℂ := fun x y => by
    simp only [inner_conj_symm, β.tsum_inner_mul_inner]
  have hc : Summable fun i => ‖c i‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa only [β.repr_apply_apply] using (memℓp_gen_iff (by simp)).1 (lp.memℓp (β.repr φ))
  have hd : Memℓp (fun i => (-1 : ℂ) ^ (1 - i) * conj (c (1 - i))) 2 :=
    memℓp_gen (((Equiv.subLeft 1).summable_iff.2 hc).congr fun i => by simp [norm_zpow])
  let ψ := β.repr.symm ⟨_, hd⟩
  have hψ : ∀ i, ⟪β i, ψ⟫_ℂ = (-1 : ℂ) ^ (1 - i) * conj (c (1 - i)) := fun i => by
    rw [← β.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simp
  -- the next two computations replace the summation index `i` by `1 + 2 * k + 2 * l - i`
  have h1 : ∀ k l, ⟪T k ψ, T l ψ⟫_ℂ = ⟪T k φ, T l φ⟫_ℂ := fun k l => by
    rw [hin, hin, ← (Equiv.subLeft (1 + 2 * k + 2 * l)).tsum_eq]
    refine tsum_congr fun i => ?_
    have hs : (-1 : ℂ) ^ (i - 2 * l) * (-1) ^ (i - 2 * k) = 1 := by
      rw [← zpow_add₀ (by norm_num)]
      exact Even.neg_one_zpow ⟨i - l - k, by ring⟩
    simp only [Equiv.subLeft_apply, hT, hψ, map_mul, map_zpow₀, map_neg, map_one,
      Complex.conj_conj]
    rw [show 1 - (1 + 2 * k + 2 * l - i - 2 * k) = i - 2 * l by ring,
      show 1 - (1 + 2 * k + 2 * l - i - 2 * l) = i - 2 * k by ring]
    linear_combination (c (i - 2 * l) * conj (c (i - 2 * k))) * hs
  have h2 : ∀ k l, ⟪T k φ, T l ψ⟫_ℂ = 0 := fun k l => by
    rw [← self_eq_neg, hin, ← tsum_neg]
    conv_lhs => rw [← (Equiv.subLeft (1 + 2 * k + 2 * l)).tsum_eq]
    refine tsum_congr fun i => ?_
    have hs : (-1 : ℂ) ^ (i - 2 * k) = -(-1) ^ (1 - (i - 2 * l)) := by
      rw [show i - 2 * k = 1 - (i - 2 * l) + (2 * (i - l - k - 1) + 1) by ring,
        zpow_add₀ (by norm_num), (odd_two_mul_add_one _).neg_one_zpow, mul_neg_one]
    simp only [Equiv.subLeft_apply, hT, hψ]
    rw [show 1 - (1 + 2 * k + 2 * l - i - 2 * l) = i - 2 * k by ring, hs,
      show 1 + 2 * k + 2 * l - i - 2 * k = 1 - (i - 2 * l) by ring]
    ring
  have hv : Orthonormal ℂ (Sum.elim (fun k => T k φ) fun k => T k ψ) := by
    classical
    rw [orthonormal_iff_ite] at hφ ⊢
    rintro (k | k) (l | l)
    · simpa using hφ k l
    · simpa using h2 k l
    · simpa using inner_eq_zero_symm.1 (h2 l k)
    · simpa using (h1 k l).trans (hφ k l)
  have hc1 : ∑' i, ‖c i‖ ^ 2 = 1 := by
    simpa [β.repr_apply_apply, hT, hφ.1] using
      (lp.norm_rpow_eq_tsum (p := 2) (by simp) (β.repr (T 0 φ))).symm
  refine ⟨ψ, HilbertBasis.mkOfOrthogonalEqBot hv ((Submodule.eq_bot_iff _).2 fun x hx => ?_),
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _⟩
  -- Bessel's inequality is an equality at `β i`: up to sign and conjugation, the inner products of
  -- `β i` with the `T k φ` are the `c n` with `n - i` even, those with the `T k ψ` the other `c n`
  refine eq_zero_of_forall_inner β fun i => inner_eq_zero_symm.1 (inner_eq_zero_of_tsum_eq hv
    (fun s => hx _ (Submodule.subset_span ⟨s, rfl⟩)) ?_)
  have he : Function.Bijective (Sum.elim (fun k => i - 2 * k) fun k => 1 - (i - 2 * k)) := by
    refine ⟨?_, fun n => ?_⟩
    · rintro (a | a) (b | b) h <;> simp at h ⊢ <;> omega
    · obtain ⟨m, h | h⟩ := Int.even_or_odd' (i - n)
      · exact ⟨.inl m, by simp only [Sum.elim_inl]; omega⟩
      · exact ⟨.inr (i - 1 - m), by simp only [Sum.elim_inr]; omega⟩
  rw [β.orthonormal.1 i, one_pow, ← hc1, ← (Equiv.ofBijective _ he).tsum_eq]
  refine tsum_congr ?_
  rintro (k | k)
  · simp [norm_inner_symm _ (β i), hT, c]
  · simp [norm_inner_symm _ (β i), hT, hψ, norm_zpow]

end Hilbert

/-! ### The resolution spaces and the wavelet at scale zero -/

section Resolution

variable {V : ℤ → Submodule ℂ L²} (hV : IsMultiresolutionApproximation V)
include hV

/-- For a multiresolution approximation `V` and integers with `k + j = l`, the function
`dilTrans j 0 f` lies in `V l` if and only if `f ∈ L²(ℝ)` lies in `V k`. -/
private lemma dilTrans_mem_iff {j k l : ℤ} (h : k + j = l) {f : L²} :
    dilTrans j 0 f ∈ V l ↔ f ∈ V k := by
  have ⟨_, _, _, _, hDil, _⟩ := hV
  have h1 : ∀ (k : ℤ) (f : L²), dilTrans 1 0 f ∈ V (k + 1) ↔ f ∈ V k := fun k f => by
    have hc : ((√((2 : ℝ) ^ (1 : ℤ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
    rw [← Submodule.smul_mem_iff _ (inv_ne_zero hc), ← hDil k f]
    filter_upwards [dilTrans_ae 1 0 f, Lp.coeFn_smul ((√((2 : ℝ) ^ (1 : ℤ)) : ℝ) : ℂ)⁻¹
      (dilTrans 1 0 f)] with x hx1 hx2
    rw [hx2, Pi.smul_apply, hx1, smul_eq_mul, inv_mul_cancel_left₀ hc, zpow_one, sub_zero]
  have h2 : ∀ (j k : ℤ) (f : L²), dilTrans j 0 f ∈ V (k + j) ↔ f ∈ V k := fun j => by
    induction j using Int.induction_on with
    | zero => simp [dilTrans_zero]
    | succ n ih =>
      intro k f
      rw [← ih k f, ← h1 (k + n), dilTrans_comp (add_comm 1 _) (B := 0) (by simp), add_assoc]
    | pred n ih =>
      intro k f
      rw [← h1, dilTrans_comp (J := -n) (by ring) (B := 0) (by simp),
        show k + (-n - 1) + 1 = k + -n by ring, ih]
  exact h ▸ h2 j k f

/-- The space `V 1` of a multiresolution approximation `V` is invariant under translations by
integers `k`. -/
private lemma trans_mem_one {f : L²} (hf : f ∈ V 1) (k : ℤ) : dilTrans 0 k f ∈ V 1 := by
  have ⟨_, _, _, _, _, hTr, _⟩ := hV
  refine hTr 1 (2 * k) f _ ?_ hf
  filter_upwards [dilTrans_ae 0 k f] with x hx
  rw [hx]
  simp

/-- The wavelet at scale zero: for a multiresolution approximation `V` there is `ψ ∈ V 1` whose
integer translates are orthonormal and orthogonal to `V 0`, and such that every vector of `V 1`
orthogonal to all these translates lies in `V 0`. -/
private lemma exists_wavelet_scale_zero :
    ∃ ψ ∈ V 1, (Orthonormal ℂ fun k : ℤ => dilTrans 0 k ψ) ∧ (∀ k : ℤ, dilTrans 0 k ψ ∈ (V 0)ᗮ) ∧
      ∀ x ∈ V 1, (∀ k : ℤ, ⟪dilTrans 0 k ψ, x⟫_ℂ = 0) → x ∈ V 0 := by
  have : ∀ j, CompleteSpace (V j) := fun j => (hV.1 j).completeSpace_coe
  obtain ⟨φ, b0, hb⟩ := exists_scaling_function hV
  have hb0 : ∀ k : ℤ, (b0 k : L²) = dilTrans 0 k φ := fun k => by
    apply Lp.ext
    filter_upwards [hb k, dilTrans_ae 0 k φ] with x h1 h2
    simp [h1, h2]
  have hφV : ∀ k : ℤ, dilTrans 0 k φ ∈ V 0 := fun k => hb0 k ▸ (b0 k).2
  have hφo : Orthonormal ℂ fun k : ℤ => dilTrans 0 k φ := by
    simpa only [Function.comp_def, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, hb0] using
      b0.orthonormal.comp_linearIsometry (V 0).subtypeₗᵢ
  have htot : ∀ y ∈ V 0, (∀ k : ℤ, ⟪dilTrans 0 k φ, y⟫_ℂ = 0) → y = 0 := fun y hy h =>
    congrArg Subtype.val (eq_zero_of_forall_inner b0 (x := ⟨y, hy⟩) fun k =>
      (congrArg (⟪·, y⟫_ℂ) (hb0 k)).trans (h k))
  -- the dilated scaling functions form a Hilbert basis of `V 1`
  have hβV : ∀ k : ℤ, dilTrans 1 k φ ∈ V 1 := fun k =>
    dilTrans_dilTrans 1 k φ ▸ (dilTrans_mem_iff hV (zero_add 1)).2 (hφV k)
  let β : HilbertBasis ℤ ℂ (V 1) := HilbertBasis.mkOfOrthogonalEqBot (v := fun k => ⟨_, hβV k⟩)
    ((V 1).subtypeₗᵢ.orthonormal_comp_iff.1 (orthonormal_dilTrans hφo 1)) <| by
      refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ((dilTrans (-1) 0).injective ?_)
      refine (htot _ ((dilTrans_mem_iff hV (add_neg_cancel 1)).2 x.2) fun k => ?_).trans
        (map_zero _).symm
      exact (inner_dilTrans (neg_add_cancel 1) (by simp) φ x).trans
        (hx _ (Submodule.subset_span ⟨k, rfl⟩))
  have hφ1 : φ ∈ V 1 := hV.2.1 0 (by simpa [dilTrans_zero] using hφV 0)
  -- translation by `k` shifts the coefficients in this basis by `2 * k`
  obtain ⟨⟨ψ, hψ1⟩, b, hbe⟩ := exists_conjugate_mirror β
    (fun k v => ⟨dilTrans 0 k v, trans_mem_one hV v.2 k⟩) (fun k i v => by
      rw [show ⇑β = _ from HilbertBasis.coe_mkOfOrthogonalEqBot _ _]
      exact inner_dilTrans (zero_add 1) (by push_cast; ring) φ v)
    (φ := ⟨φ, hφ1⟩) ((V 1).subtypeₗᵢ.orthonormal_comp_iff.1 hφo)
  have hφ : ∀ k : ℤ, (b (.inl k) : L²) = dilTrans 0 k φ := fun k => by rw [hbe]; rfl
  have hψ : ∀ k : ℤ, (b (.inr k) : L²) = dilTrans 0 k ψ := fun k => by rw [hbe]; rfl
  have hψ0 : ∀ k : ℤ, dilTrans 0 k ψ ∈ (V 0)ᗮ := fun k => by
    obtain ⟨p, hp, q, hq, h⟩ := (V 0).exists_add_mem_mem_orthogonal (dilTrans 0 k ψ)
    have h0 : p = 0 := htot p hp fun l => by
      have h' : ⟪dilTrans 0 l φ, dilTrans 0 k ψ⟫_ℂ = 0 := by
        rw [← hφ, ← hψ]
        exact b.orthonormal.2 Sum.inl_ne_inr
      rwa [h, inner_add_right, hq _ (hφV l), add_zero] at h'
    rwa [h, h0, zero_add]
  refine ⟨ψ, hψ1, ?_, hψ0, fun x hx hxψ => ?_⟩
  · simpa only [Function.comp_def, Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, hψ] using
      (b.orthonormal.comp _ Sum.inr_injective).comp_linearIsometry (V 1).subtypeₗᵢ
  · obtain ⟨r, hr, s, hs, rfl⟩ := (V 0).exists_add_mem_mem_orthogonal x
    have hs1 : s ∈ V 1 := (Submodule.add_mem_iff_right _ (hV.2.1 0 hr)).1 hx
    have h0 : s = 0 := congrArg Subtype.val <| eq_zero_of_forall_inner b (x := ⟨s, hs1⟩) <| by
      rintro (k | k)
      · exact (congrArg (⟪·, s⟫_ℂ) (hφ k)).trans (hs _ (hφV k))
      · refine (congrArg (⟪·, s⟫_ℂ) (hψ k)).trans ?_
        simpa only [inner_add_right, inner_eq_zero_symm.1 (hψ0 k r hr), zero_add] using hxψ k
    rwa [h0, add_zero]

end Resolution

/-! ### The wavelet basis -/

/-- **Wavelet orthonormal basis of a multiresolution approximation** (S. Mallat,
*Multiresolution approximations and wavelet orthonormal bases of `L²(ℝ)`*, Trans. Amer. Math.
Soc. 315 (1989), Section 4, the conclusion after (70)). If `(V_j)` is a multiresolution
approximation of `L²(ℝ)`, there is a wavelet `ψ ∈ L²(ℝ)` such that the functions
`x ↦ √(2^j) ψ(2^j x - k)`, `(j, k) ∈ ℤ²`, form an orthonormal basis of `L²(ℝ)`, and those of
scale `j` lie in the orthogonal complement `O_j` of `V_j` in `V_{j+1}` (so that, the `O_j` being
mutually orthogonal, they form an orthonormal basis of `O_j`). -/
theorem exists_wavelet_hilbertBasis {V : ℤ → Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ))}
    (hV : IsMultiresolutionApproximation V) :
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ), ∃ b : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      (∀ jk : ℤ × ℤ, ⇑(b jk : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun x => ((Real.sqrt ((2 : ℝ) ^ jk.1) : ℝ) : ℂ) * ψ ((2 : ℝ) ^ jk.1 * x - jk.2)) ∧
      ∀ (j k : ℤ), (b (j, k) : Lp ℂ 2 (volume : Measure ℝ)) ∈ V (j + 1) ∧
        (b (j, k) : Lp ℂ 2 (volume : Measure ℝ)) ∈ (V j)ᗮ := by
  have ⟨hClosed, hSucc, hDense, hInter, _⟩ := hV
  have : ∀ j, CompleteSpace (V j) := fun j => (hClosed j).completeSpace_coe
  have hMono : Monotone V := monotone_int_of_le_succ hSucc
  obtain ⟨ψ, hψ1, hψo, hψ0, hψt⟩ := exists_wavelet_scale_zero hV
  -- the atom `dilTrans j k ψ` of scale `j` lies in `V (j + 1)` and is orthogonal to `V j`
  have hatomV : ∀ j k : ℤ, dilTrans j k ψ ∈ V (j + 1) := fun j k =>
    dilTrans_dilTrans j k ψ ▸ (dilTrans_mem_iff hV (add_comm 1 j)).2 (trans_mem_one hV hψ1 k)
  have hatomO : ∀ j k : ℤ, dilTrans j k ψ ∈ (V j)ᗮ := fun j k y hy => by
    rw [← dilTrans_zero y, ← dilTrans_dilTrans j k, inner_dilTrans (add_neg_cancel j) (B := 0)
      (by simp)]
    exact hψ0 k _ ((dilTrans_mem_iff hV (add_neg_cancel j)).2 hy)
  have horth : Orthonormal ℂ fun jk : ℤ × ℤ => dilTrans jk.1 jk.2 ψ := by
    have hlt : ∀ {j j' : ℤ} (k k' : ℤ), j < j' → ⟪dilTrans j k ψ, dilTrans j' k' ψ⟫_ℂ = 0 :=
      fun k k' h => hatomO _ k' _ (hMono h (hatomV _ k))
    refine ⟨fun jk => (orthonormal_dilTrans hψo jk.1).1 jk.2, ?_⟩
    rintro ⟨j, k⟩ ⟨j', k'⟩ hne
    rcases lt_trichotomy j j' with h | rfl | h
    · exact hlt k k' h
    · exact (orthonormal_dilTrans hψo j).2 fun hk => hne (congrArg (Prod.mk j) hk)
    · exact inner_eq_zero_symm.1 (hlt k' k h)
  -- a vector of `V (j + 1)` orthogonal to the atoms of scale `j` lies in `V j`
  have hstep : ∀ (j : ℤ) {p : L²}, p ∈ V (j + 1) → (∀ k : ℤ, ⟪dilTrans j k ψ, p⟫_ℂ = 0) →
      p ∈ V j := fun j p hp h =>
    (dilTrans_mem_iff hV (add_neg_cancel j)).1 <| hψt _ ((dilTrans_mem_iff hV (by ring)).2 hp)
      fun k => (inner_dilTrans (neg_add_cancel j) (by simp) ψ p).trans (h k)
  have htotal : (Submodule.span ℂ (Set.range fun jk : ℤ × ℤ => dilTrans jk.1 jk.2 ψ))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => hDense.eq_zero_of_inner_right ℂ fun y hy => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    obtain ⟨p, hp, q, hq, hpq⟩ := (V j).exists_add_mem_mem_orthogonal z
    -- the projection `p` of `z` to `V j` lies in every resolution space, so it vanishes
    have hpV : ∀ i, p ∈ V i := fun i => by
      induction i using Int.inductionOn' (b := j) with
      | zero => exact hp
      | succ i _ ih => exact hSucc i ih
      | pred i hi ih =>
        refine hstep _ (by rwa [sub_add_cancel]) fun k => ?_
        have h : ⟪dilTrans (i - 1) k ψ, z⟫_ℂ = 0 := hz _ (Submodule.subset_span ⟨(i - 1, k), rfl⟩)
        have hm : dilTrans (i - 1) k ψ ∈ V j := hMono (by omega) (hatomV (i - 1) k)
        rwa [hpq, inner_add_right, hq _ hm, add_zero] at h
    rw [hpq, hInter p hpV, zero_add]
    exact hq y hj
  refine ⟨ψ, HilbertBasis.mkOfOrthogonalEqBot horth htotal, fun jk => ?_, fun j k => ?_⟩ <;>
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  · exact dilTrans_ae jk.1 jk.2 ψ
  · exact ⟨hatomV j k, hatomO j k⟩

end
end MathlibExt.Analysis.Wavelet.MultiresolutionWanted
