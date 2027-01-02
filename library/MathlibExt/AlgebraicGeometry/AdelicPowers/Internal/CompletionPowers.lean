/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
public import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.ModelPowers
public import MathlibExt.AlgebraicGeometry.AllPlacePower
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.LineBundlePullback

/-!
# Tensor powers of completed adelic metrics

Let `L` be a line bundle on a scheme `X` over a field `K` with a family of places. A rational model
metric of denominator `d` on `L` is given by a model of `L ^ ⊗ d`. The points of the fixed-gauge
completion considered here are the classes of Cauchy sequences of such metrics.

## Main definitions and results

* `rationalModelPower`: the `r`-th tensor power of a rational model metric, which has the same
  denominator and the `r`-th tensor power of the model.
* `sequencePower`: the `r`-th tensor power of a Cauchy sequence of rational model metrics. The norms
  of its class are the `r`-th powers of those of the class of the sequence.
* `exists_tensorResult`: the class of the `(r + 1)`-st tensor powers of a Cauchy sequence is the
  tensor product of any `r`-th power of its class with this class.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicCompletionEvaluations
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres (CompletedResidue evaluateSection)
open WantedExt.AlgebraicGeometry.RationalAdelicModelOperations (allPlacePower)
open _root_.AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L : X.left.Modules} {d r : ℕ}

local notation "ev" => evaluateSection _ _ _

/-! ### Tensor powers on the completed fibres at all places -/

private theorem placeSection_eq (U : X.left.Opens) (s : Γ(L, U)) (v : A.places) :
    placeSection U s v = localPullbackOn (placeProjection A X v) L U
      (placeProjection A X v ⁻¹ᵁ U) le_rfl s :=
  localPullbackSection_eq (placeProjection A X v) L U s

-- The map `z ↦ z ^ ⊗ n` from the completed fibre of a line bundle `L` at a point over a place to
-- that of `L ^ ⊗ n`.
private def powerFibre (hL : IsLineBundle L) (n : ℕ) (v : A.places)
    (p : Point (A := A) (X := X) v) : Vector (L := L) v p → Vector (L := power L n) v p :=
  ((HomogeneousMap.tensorPow L n).pullback (placeProjection A X v) hL).fibre p (hL.pullback _)

private theorem powerFibre_placeSection (hL : IsLineBundle L) (n : ℕ) (v : A.places)
    (p : Point (A := A) (X := X) v) {V : X.left.Opens} (l : Γ(L, V))
    (hp : placeProjection A X v p.schemePoint ∈ V) :
    powerFibre hL n v p (ev (placeSection V l v) p hp) =
      ev (placeSection V (powerSectionAt L V l n) v) p hp := by
  refine (fibre_evaluateSection p _ (hL.pullback _) (placeSection V l v) hp).trans
    (congrArg (fun t ↦ ev t p hp) ?_)
  rw [placeSection_eq, placeSection_eq]
  exact HomogeneousMap.pullback_map _ _ hL _ _ _ _

private theorem exists_placeSection_ne_zero (hL : IsLineBundle L) (v : A.places)
    (p : Point (A := A) (X := X) v) :
    ∃ (V : X.left.Opens) (l : Γ(L, V)) (hp : placeProjection A X v p.schemePoint ∈ V),
      ev (placeSection V l v) p hp ≠ 0 :=
  let ⟨V, hV, l, hl⟩ := exists_frame hL (placeProjection A X v p.schemePoint)
  ⟨V, l, hV, evaluateSection_ne_zero p (by
    rw [placeSection_eq]
    exact frame_localPullbackOn _ le_rfl hl) hV⟩

private theorem exists_eq_smul_powerFibre (hL : IsLineBundle L) (n : ℕ) (v : A.places)
    (p : Point (A := A) (X := X) v) {w : Vector (L := L) v p} (hw : w ≠ 0)
    (z : Vector (L := power L n) v p) :
    ∃ c : CompletedResidue (A.completion v) (placeScheme A X v) p, z = c • powerFibre hL n v p w :=
  exists_eq_smul_of_ne_zero p ((hL.power n).pullback _) (fibre_ne_zero p _ (hL.pullback _) hw) z

private theorem map_eq_powerFibre (hL : IsLineBundle L) {n : ℕ}
    (F : AllPlacePower (A := A) (X := X) (L := L) n) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p) :
    F.map v p z = powerFibre hL n v p z := by
  obtain ⟨V, l, hp, h0⟩ := exists_placeSection_ne_zero hL v p
  obtain ⟨c, rfl⟩ := exists_eq_smul_of_ne_zero p (hL.pullback _) h0 z
  refine (F.homogeneous v p c _).trans ((congrArg (c ^ n • ·) ?_).trans
    (fibre_smul p _ (hL.pullback _) c _).symm)
  exact (F.section_normalized V l v p hp).trans (powerFibre_placeSection hL n v p l hp).symm

/-! ### Powers of rational model metrics -/

private theorem exists_swapMap (hL : IsLineBundle L) (d r : ℕ) :
    ∃ ψ : HomogeneousMap (power L d) (power (power L r) d) r, ∀ (U : X.left.Opens) (s : Γ(L, U)),
      ψ.map U (powerSectionAt L U s d) = powerSectionAt _ U (powerSectionAt L U s r) d := by
  obtain ⟨e, he⟩ := exists_iso_power_power hL d r
  exact ⟨(HomogeneousMap.tensorPow (power L d) r).mapIso e, he⟩

-- For a line bundle `L` and natural numbers `d` and `r`, a homogeneous map of degree `r` from the
-- sections of `L ^ ⊗ d` to those of `(L ^ ⊗ r) ^ ⊗ d` which sends `s ^ ⊗ d` to `(s ^ ⊗ r) ^ ⊗ d`
-- for every section `s` of `L`.
def swapMap (hL : IsLineBundle L) (d r : ℕ) :
    HomogeneousMap (power L d) (power (power L r) d) r :=
  (exists_swapMap hL d r).choose

private theorem swapMap_powerSectionAt (hL : IsLineBundle L) (d r : ℕ) (U : X.left.Opens)
    (s : Γ(L, U)) :
    (swapMap hL d r).map U (powerSectionAt L U s d) =
      powerSectionAt _ U (powerSectionAt L U s r) d :=
  (exists_swapMap hL d r).choose_spec U s

private theorem map_powerFibre (hL : IsLineBundle L) (hL' : IsLineBundle (power L d))
    (F : AllPlacePower (A := A) (X := X) (L := L) d)
    (F' : AllPlacePower (A := A) (X := X) (L := power L r) d) (v : A.places)
    (p : Point (A := A) (X := X) v) {V : X.left.Opens} (l : Γ(L, V))
    (hp : placeProjection A X v p.schemePoint ∈ V) :
    F'.map v p (powerFibre hL r v p (ev (placeSection V l v) p hp)) =
      ((swapMap hL d r).pullback (placeProjection A X v) hL').fibre p (hL'.pullback _)
        (F.map v p (ev (placeSection V l v) p hp)) := by
  have h : ((swapMap hL d r).pullback (placeProjection A X v) hL').map _
      (placeSection V (powerSectionAt L V l d) v) =
        placeSection V (powerSectionAt _ V (powerSectionAt L V l r) d) v := by
    rw [placeSection_eq, placeSection_eq, ← swapMap_powerSectionAt hL]
    exact HomogeneousMap.pullback_map _ _ hL' _ _ _ _
  rw [powerFibre_placeSection, F.section_normalized, F'.section_normalized]
  exact ((fibre_evaluateSection p _ _ _ hp).trans (congrArg (fun t ↦ ev t p hp) h)).symm

private theorem root_normalized_power (N : ModelMetric (A := A) (X := X) (L := L))
    (hL : IsLineBundle L) (hQ : IsLineBundle (power (power L r) N.denominator))
    (F : AllPlacePower (A := A) (X := X) (L := power L r) N.denominator) (v : A.places)
    (p : Point (A := A) (X := X) v)
    (z : Fibre (metricPower N.metric (.tensorPow L r) (hL.power r)) v p) :
    norm (metricPower N.integral.metric (swapMap hL N.denominator r) hQ) v p (F.map v p z) =
      norm (metricPower N.metric (.tensorPow L r) (hL.power r)) v p z ^ (N.denominator : ℕ) := by
  obtain ⟨V, l, hp, h0⟩ := exists_placeSection_ne_zero hL v p
  obtain ⟨c, rfl⟩ := exists_eq_smul_powerFibre hL r v p h0 z
  have h1 := norm_metricPower N.integral.metric (swapMap hL N.denominator r) hQ
    N.integral.metric.line v p (N.integral.metric.line.pullback _)
      (N.power.map v p (ev (placeSection V l v) p hp))
  have h2 : norm (metricPower N.metric (.tensorPow L r) (hL.power r)) v p
      (powerFibre hL r v p (ev (placeSection V l v) p hp)) =
        norm N.metric v p (ev (placeSection V l v) p hp) ^ r :=
    norm_metricPower N.metric (.tensorPow L r) (hL.power r) hL v p (hL.pullback _) _
  rw [F.homogeneous, norm_smul_fibre, norm_smul_fibre,
    map_powerFibre hL N.integral.metric.line N.power F v p l hp, h1, N.root_normalized, h2,
    norm_pow, mul_pow, pow_right_comm]

-- The `r`-th tensor power of a rational model metric of denominator `d` on a line bundle `L`: the
-- rational model metric of denominator `d` on `L ^ ⊗ r` given by the `r`-th power of the model of
-- `L ^ ⊗ d`, considered as a model of `(L ^ ⊗ r) ^ ⊗ d`.
@[expose] def rationalModelPower (N : ModelMetric (A := A) (X := X) (L := L)) (r : ℕ) :
    ModelMetric (A := A) (X := X) (L := power L r) where
  denominator := N.denominator
  integral := integralModelPower N.integral (swapMap N.metric.line N.denominator r)
    ((N.metric.line.power r).power N.denominator)
  compactification := (nonempty_extension_modelPower (swapMap N.metric.line N.denominator r)
    N.compactification ((N.metric.line.power r).power N.denominator)).some
  metric := metricPower N.metric (.tensorPow L r) (N.metric.line.power r)
  power := allPlacePower A X (power L r) (N.metric.line.power r) N.denominator
  root_normalized := by
    exact root_normalized_power N N.metric.line ((N.metric.line.power r).power N.denominator) _

private theorem norm_rationalModelPower (hL : IsLineBundle L)
    (N : ModelMetric (A := A) (X := X) (L := L)) (v : A.places) (p : Point (A := A) (X := X) v)
    (z : Fibre N.metric v p) :
    norm (rationalModelPower N r).metric v p (powerFibre hL r v p z) = norm N.metric v p z ^ r :=
  norm_metricPower N.metric (.tensorPow L r) (hL.power r) hL v p (hL.pullback _) z

/-! ### Powers of Cauchy sequences and of their classes -/

variable {B : EffectiveBoundary A X}

private theorem isCauchy_power (S : ModelSequence (L := L) B) (r : ℕ) :
    IsCauchy B fun n ↦ (rationalModelPower (S.model n) r).metric := by
  have hL := (S.model 0).metric.line
  intro ε hε
  have hr : (0 : ℝ) < r + 1 := by positivity
  obtain ⟨N, hN⟩ := S.cauchy (ε / (r + 1)) (div_pos hε hr)
  refine ⟨N, fun m n hm hn v p z hz ↦ ?_⟩
  obtain ⟨V, l, hp, h0⟩ := exists_placeSection_ne_zero hL v p
  obtain ⟨c, rfl⟩ := exists_eq_smul_powerFibre hL r v p h0 z
  have hc : c ≠ 0 := fun h ↦ hz (by rw [h, zero_smul])
  let w := ev (placeSection V l v) p hp
  have key (i : ℕ) : Real.log (norm (rationalModelPower (S.model i) r).metric v p
      (c • powerFibre hL r v p w)) =
        Real.log ‖c‖ + r * Real.log (norm (S.model i).metric v p w) := by
    rw [norm_smul_fibre, norm_rationalModelPower, Real.log_mul (norm_ne_zero_iff.2 hc)
      (pow_ne_zero r fun h ↦ h0 ((norm_zero_iff _ _ _ _).1 h)), Real.log_pow]
  have h2 : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hr]
    nlinarith
  calc _ = |(r : ℝ) * (Real.log (norm (S.model m).metric v p w) -
              Real.log (norm (S.model n).metric v p w))| := by
        refine congrArg _ ((congrArg₂ (· - ·) (key m) (key n)).trans ?_)
        ring
    _ ≤ r * (ε / (r + 1) * gauge A X B.toBoundary v p) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        exact mul_le_mul_of_nonneg_left (hN m n hm hn v p w h0) (Nat.cast_nonneg r)
    _ ≤ ε * gauge A X B.toBoundary v p := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (B.nonnegative v p)

-- The `r`-th tensor power of a Cauchy sequence of rational model metrics on `L`, a Cauchy sequence
-- of rational model metrics on `L ^ ⊗ r`.
@[expose] def sequencePower (S : ModelSequence (L := L) B) (r : ℕ) :
    ModelSequence (L := power L r) B where
  base := S.base
  model n := rationalModelPower (S.model n) r
  common_base := S.common_base
  cauchy := by exact isCauchy_power S r

private theorem fibreNorm_smul (m : BoundaryMetricCompletion (L := L) B) (v : A.places)
    (p : Point (A := A) (X := X) v) (c : CompletedResidue (A.completion v) (placeScheme A X v) p)
    (z : Vector (L := L) v p) : fibreNorm B m v p (c • z) = ‖c‖ * fibreNorm B m v p z := by
  refine Quotient.inductionOn m fun f ↦ ?_
  refine tendsto_nhds_unique (fibreNorm_tendsto B f v p (c • z)) ?_
  refine ((fibreNorm_tendsto B f v p z).const_mul ‖c‖).congr fun n ↦ ?_
  exact (norm_smul_fibre _ v p c z).symm

private theorem fibreNorm_sequencePower (hL : IsLineBundle L) (S : ModelSequence (L := L) B)
    (v : A.places) (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p) :
    fibreNorm B (sequencePower S r).class v p (powerFibre hL r v p z) =
      fibreNorm B S.class v p z ^ r := by
  refine tendsto_nhds_unique (fibreNorm_tendsto B (sequencePower S r).toCauchy v p _) ?_
  refine ((fibreNorm_tendsto B S.toCauchy v p z).pow r).congr fun n ↦ ?_
  exact (norm_rationalModelPower hL (S.model n) v p z).symm

-- The norms of the class of the `r`-th tensor powers of a Cauchy sequence are the `r`-th powers of
-- those of its class.
theorem fibreNorm_sequencePower_map (S : ModelSequence (L := L) B)
    (F : AllPlacePower (A := A) (X := X) (L := L) r) (v : A.places) (p : Point (A := A) (X := X) v)
    (z : Vector (L := L) v p) :
    fibreNorm B (sequencePower S r).class v p (F.map v p z) = fibreNorm B S.class v p z ^ r := by
  have hL := (S.model 0).metric.line
  rw [map_eq_powerFibre hL F, fibreNorm_sequencePower]

-- Let `m` be the class of a Cauchy sequence of rational model metrics on a line bundle `L`, and let
-- `P` be an `r`-th tensor power of `m`. The class of the `(r + 1)`-st tensor powers of the sequence
-- is a tensor product of `P` and `m`.
theorem exists_tensorResult (S : ModelSequence (L := L) B) {m : FixedGaugeAdelicMetric (L := L) B}
    (hm : S.class = m.val) {F : AllPlacePower (A := A) (X := X) (L := L) r}
    (P : PowerResult B m r F) (T : AllPlaceTensor (A := A) (X := X) (L := power L r) (M := L)) :
    ∃ R : TensorResult B T P.metric m, R.metric.val = (sequencePower S (r + 1)).class := by
  have hL := (S.model 0).metric.line
  refine ⟨⟨⟨(sequencePower S (r + 1)).class, sequencePower S (r + 1), rfl⟩, fun v p z w ↦ ?_⟩, rfl⟩
  obtain ⟨V, l, hp, h0⟩ := exists_placeSection_ne_zero hL v p
  let e := ev (placeSection V l v) p hp
  obtain ⟨c, rfl⟩ := exists_eq_smul_powerFibre hL r v p h0 z
  obtain ⟨d, rfl⟩ := exists_eq_smul_of_ne_zero p (hL.pullback _) h0 w
  have h1 : T.map v p (powerFibre hL r v p e ⊗ₜ e) = powerFibre hL (r + 1) v p e := by
    rw [powerFibre_placeSection, powerFibre_placeSection]
    exact T.normalized V (powerSectionAt L V l r) l v p hp
  have h2 : fibreNorm B P.metric.val v p (powerFibre hL r v p e) = fibreNorm B m.val v p e ^ r := by
    rw [← map_eq_powerFibre hL F]
    exact P.normalized v p e
  have h3 : fibreNorm B (sequencePower S (r + 1)).class v p (powerFibre hL (r + 1) v p e) =
      fibreNorm B m.val v p e ^ (r + 1) := by
    rw [fibreNorm_sequencePower, hm]
  rw [TensorProduct.smul_tmul_smul, map_smul, h1, fibreNorm_smul, fibreNorm_smul, fibreNorm_smul,
    h2, h3, norm_mul, pow_succ]
  ring

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
