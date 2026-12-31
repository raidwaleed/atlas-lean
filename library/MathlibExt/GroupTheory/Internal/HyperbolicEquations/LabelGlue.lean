/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.GuardedTransport
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LabelCocycle

/-!
# Gluing labelled deformations on a tree
-/

@[expose] public section

open MulAction Set Metric Filter

namespace MathlibExt.GroupTheory.Shortening.Internal.Labels

variable {G U Z X : Type*} [Group G] [Group U] [MulAction G Z] [MulAction G X]
  {f : G →* U} (l : Labels f Z) {S : Subgroup U} {M : Set (Subgroup G)}
  {A : SimpleGraph X} {B : G → X → S} {v : X → Z → U}

-- An edge element respects the endpoint labels.
private def Fits (v : X → Z → U) (x y : X) (d : S) : Prop :=
  ∀ z, l.here x z → l.here y z → (d : U) * v y z * (d : U)⁻¹ = v x z

private theorem fits_inv {x y : X} {d : S} (h : l.Fits v x y d) : l.Fits v y x d⁻¹ := by
  intro z hy hx
  rw [h z hx hy |>.symm, Subgroup.coe_inv]; group

private theorem fits_smul (hv : ∀ g : G, ∀ x : X, ∀ z : Z,
    v (g • x) (g • z) = (B g x : U) * v x z * (B g x : U)⁻¹)
    (g : G) {x y : X} {d : S} (h : l.Fits v x y d) :
    l.Fits v (g • x) (g • y) (B g x * d * (B g y)⁻¹) := by
  intro z hx hy
  obtain ⟨t, rfl⟩ : ∃ t, g • t = z := ⟨g⁻¹ • z, smul_inv_smul _ _⟩
  rw [l.here_smul] at hx hy
  rw [hv, hv, ← h t hx hy, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
  group

private theorem glue_values (hA : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hv : ∀ g : G, ∀ x : X, ∀ z : Z, v (g • x) (g • z) = (B g x : U) * v x z * (B g x : U)⁻¹)
    {ψ : G →* S} {a : X → S} (hψ : ∀ g x, ψ g = a (g • x) * B g x * (a x)⁻¹)
    (ha : ∀ x y, A.Adj x y → l.Fits v x y ((a x)⁻¹ * a y)) :
    ∃ w : Z → U, (∀ g : G, ∀ z, w (g • z) = (ψ g : U) * w z * (ψ g : U)⁻¹) ∧
      ∀ x z, l.here x z → w z = (a x : U) * v x z * (a x : U)⁻¹ := by
  classical
  let t (x : X) (z : Z) := (a x : U) * v x z * (a x : U)⁻¹
  have he {x y : X} (h : A.Adj x y) {z} (hx : l.here x z) (hy : l.here y z) :
      t x z = t y z := by
    unfold t
    rw [← ha _ _ h z hx hy, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  let w (z : Z) := if h : ∃ x : X, l.here x z then t h.choose z else 1
  have hw (x : X) (z : Z) (hx : l.here x z) : w z = t x z := by
    have hh : ∃ y : X, l.here y z := ⟨x, hx⟩
    unfold w
    rw [dite_eq_left hh]
    exact l.along hA hact (v := fun y => t y z) (fun _ _ h => he h) hh.choose_spec hx
  refine ⟨w, fun g z => ?_, hw⟩
  by_cases hh : ∃ x : X, l.here x z
  · obtain ⟨x, hx⟩ := hh
    rw [hw _ _ ((l.here_smul g x z).mpr hx), hw _ _ hx, hψ g x]
    unfold t
    rw [hv, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
    group
  · have hh' : ¬ ∃ x : X, l.here x (g • z) := by
      rintro ⟨x, hx⟩
      apply hh
      refine ⟨g⁻¹ • x, (l.here_smul g _ _).mp ?_⟩
      rwa [smul_inv_smul]
    simp [w, hh, hh']

variable {Γ ι : Type*} [Group Γ] [Finite ι] {P : Group.Generators Γ ι} {δ : ℝ}
  {μ : ℕ → ℝ} {ω : Ultrafilter ℕ}
  {f : G →* Germ (ω : Filter ℕ) Γ} (l : Labels f Z)

private theorem fit_edge (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) {B : G → X → sublinear P ω μ}
    {v : X → Z → Germ (ω : Filter ℕ) Γ} (hc : ∀ x : X, l.Local M x (fun g => B g x) (v x))
    (x y : X) (he : stabilizer G x ⊓ stabilizer G y ∈ M) :
    ∃ d : sublinear P ω μ, l.Fits v x y d ∧ ∀ k : G, k • x = x → k • y = y →
      d * B k y = B k x * d := by
  let E := stabilizer G x ⊓ stabilizer G y
  obtain ⟨a, ha, ha'⟩ := hc x E he inf_le_left
  obtain ⟨b, hb, hb'⟩ := hc y E he inf_le_right
  obtain ⟨w, hw, ht⟩ := guarded_transport hP hμ (fun e : E => f e) a⁻¹ b⁻¹
    (fun e => by rw [inv_inv, ← ha _ e.2]; exact (B _ _).2)
    (fun e => by rw [inv_inv, ← hb _ e.2]; exact (B _ _).2)
  rw [inv_inv] at ht
  have h (u : Germ (ω : Filter ℕ) Γ) (hu : Commute w u) :
      a * w * b⁻¹ * (b * u * b⁻¹) * (a * w * b⁻¹)⁻¹ = a * u * a⁻¹ := by
    calc
      _ = a * (w * u) * w⁻¹ * a⁻¹ := by group
      _ = _ := by rw [hu.eq]; group
  refine ⟨⟨a * w * b⁻¹, ht⟩, fun z hx hy => ?_, fun k hx hy => ?_⟩
  · have hz := l.meet hx hy
    obtain ⟨e, hm, ht', hu⟩ := l.witness hz
    rw [ha' _ hz, hb' _ hz]
    exact h _ ((mem_guardedCentralizer.mp hw).2 ⟨e, hm⟩ ht' _ hu)
  · apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ha k ⟨hx, hy⟩, hb k ⟨hx, hy⟩]
    exact mul_inv_eq_iff_eq_mul.mp (h _ ((mem_guardedCentralizer.mp hw).1 ⟨k, hx, hy⟩))

-- Assemble compatible labelled deformations on a tree.
theorem deforms_tree (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (hA : A.IsTree)
    (hact : ∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x)
    (hM : ∀ L ∈ M, ∀ g : G, L.map (MulAut.conj g).toMonoidHom ∈ M)
    (hfix : ∀ L ∈ M, ∃ x : X, L ≤ stabilizer G x)
    (hedge : ∀ x y, A.Adj x y → stabilizer G x ⊓ stabilizer G y ∈ M)
    (h : ∀ x : X, (l.restrict (stabilizer G x)).Deforms (sublinear P ω μ) (atVertex M x)) :
    l.Deforms (sublinear P ω μ) M := by
  obtain ⟨B, v, hB, hv, hc⟩ := l.induce hM h
  obtain ⟨ψ, a, hψ, ha⟩ := hB.glue_with hA hact hni (l.Fits v)
    (fun g _ _ _ _ => l.fits_smul hv g) (fun _ _ _ => l.fits_inv)
    (fun x y hxy => l.fit_edge hP hμ hc x y (hedge x y hxy))
  obtain ⟨w, hw, he⟩ := l.glue_values hA hact hv hψ ha
  refine ⟨ψ, w, hw, fun L hL => ?_⟩
  obtain ⟨x, hx⟩ := hfix L hL
  obtain ⟨c, hcx, hcz⟩ := hc x L hL hx
  refine ⟨(a x : Germ (ω : Filter ℕ) Γ) * c, fun g hg => ?_, fun z hz => ?_⟩
  · rw [hψ g x, show g • x = x from hx hg, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, hcx g hg]
    group
  · rw [he x z (l.mono hx hz), hcz z hz]; group

end MathlibExt.GroupTheory.Shortening.Internal.Labels
