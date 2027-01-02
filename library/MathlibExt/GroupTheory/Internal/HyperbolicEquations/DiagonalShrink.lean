/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearSplittings

/-!
# Diagonal deformations to sublinear representations
-/

@[expose] public section

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {ω : Ultrafilter ℕ} {μ : ℕ → ℝ}

-- Suppose each of a countable family of tests on two indices holds for all sufficiently large
-- first indices and, given such a first index, for almost every second index. If `μ` tends to
-- infinity along the ultrafilter, a single choice of the first index depending on the second
-- makes each test hold almost everywhere.
theorem exists_diagonal {I : Type*} [Countable I] (hμ : Tendsto μ ω atTop)
    (C : I → ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in atTop, ∀ᶠ k in ω, C i n k) :
    ∃ σ : ℕ → ℕ, ∀ i, ∀ᶠ k in ω, C i (σ k) k := by
  classical
  cases isEmpty_or_nonempty I with
  | inl => exact ⟨fun _ => 0, isEmptyElim⟩
  | inr =>
    obtain ⟨e, he⟩ := exists_surjective_nat I
    have ht (m : ℕ) : ∃ n, ∀ᶠ k in ω, ∀ i ≤ m, C (e i) n k := by
      have hs : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic m, ∀ᶠ k in ω, C (e i) n k :=
        (Set.finite_Iic m).eventually_all.mpr fun i _ => h (e i)
      obtain ⟨n, hn⟩ := hs.exists
      exact ⟨n, (Set.finite_Iic m).eventually_all.mpr hn⟩
    choose n hn using ht
    let good k m := ∀ i ≤ m, C (e i) (n m) k
    let t k := Nat.findGreatest (good k) ⌊μ k⌋₊
    refine ⟨fun k => n (t k), fun i => ?_⟩
    obtain ⟨j, rfl⟩ := he i
    filter_upwards [hμ.eventually_ge_atTop j, hn j] with k hk hkj
    have hj : good k j := hkj
    have hle : j ≤ ⌊μ k⌋₊ := Nat.le_floor hk
    exact Nat.findGreatest_spec hle hj j (Nat.le_findGreatest hle hj)

variable {G Γ : Type*} [Group G] [Group Γ] {ι : Type*} {P : Group.Generators Γ ι}

-- A sequence representing the given germ has rescaled length tending to `d`.
def LengthLimit (P : Group.Generators Γ ι) (ω : Ultrafilter ℕ) (μ : ℕ → ℝ)
    (x : Germ (ω : Filter ℕ) Γ) (d : ℝ) : Prop :=
  ∃ r : ℕ → Γ, Germ.ofFun r = x ∧ Tendsto (fun k => (P.wordLength (r k) : ℝ) / μ k) ω (𝓝 d)

-- Let `G` be countable, the scale diverge, and `H` be a countable family of subgroups. If
-- homomorphisms `f n` to the ultrapower are conjugate to `ρ` on each member of `H`, and the
-- limits of their rescaled lengths exist and tend pointwise to zero with `n`, then `ρ` has a
-- deformation into the sublinear subgroup up to conjugacy on the members of `H`.
theorem shrinks_of_lengthLimit [Countable G] (hμ : Tendsto μ ω atTop)
    {H : Set (Subgroup G)} (hH : H.Countable) (ρ : G →* Germ (ω : Filter ℕ) Γ)
    (f : ℕ → G →* Germ (ω : Filter ℕ) Γ) (d : ℕ → G → ℝ)
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hf : ∀ n x, LengthLimit P ω μ (f n x) (d n x))
    (hc : ∀ n, ∀ A ∈ H, ∃ c, ∀ x ∈ A, f n x = c * ρ x * c⁻¹) :
    Shrinks (sublinear P ω μ) ρ H := by
  have : Countable H := hH.to_subtype
  choose r hr hlen using hf
  have hv : ∀ x, ∃ v : ℕ → Γ, Germ.ofFun v = ρ x := fun x =>
    Germ.inductionOn (ρ x) fun v => ⟨v, rfl⟩
  choose v hv using hv
  have hw : ∀ n, ∀ A : H, ∃ w : ℕ → Γ, ∀ x ∈ A.val,
      f n x = Germ.ofFun w * ρ x * (Germ.ofFun w)⁻¹ := by
    intro n A
    obtain ⟨c, he⟩ := hc n A A.property
    obtain ⟨w, rfl⟩ := show ∃ w : ℕ → Γ, Germ.ofFun w = c from
      Germ.inductionOn c fun w => ⟨w, rfl⟩
    exact ⟨w, he⟩
  choose w hw using hw
  let C : (G × G) ⊕ (H × G) ⊕ (ℕ × G) → ℕ → ℕ → Prop
    | .inl (x, y), n, k => r n (x * y) k = r n x k * r n y k
    | .inr (.inl (A, x)), n, k => x ∈ A.val → r n x k = w n A k * v x k * (w n A k)⁻¹
    | .inr (.inr (m, x)), n, k => (P.wordLength (r n x k) : ℝ) / μ k < 1 / (m + 1 : ℝ)
  have hC : ∀ i, ∀ᶠ n in atTop, ∀ᶠ k in ω, C i n k := by
    rintro (⟨x, y⟩ | ⟨A, x⟩ | ⟨m, x⟩)
    · refine Eventually.of_forall fun n => ?_
      have he : Germ.ofFun (l := (ω : Filter ℕ)) (r n (x * y)) =
          (Germ.ofFun (r n x)) * Germ.ofFun (r n y) := by
        rw [hr, hr, hr, map_mul]
      exact Germ.coe_eq.mp he
    · refine Eventually.of_forall fun n => ?_
      by_cases hx : x ∈ A.val
      · have he : Germ.ofFun (l := (ω : Filter ℕ)) (r n x) =
            Germ.ofFun (w n A) * Germ.ofFun (v x) *
            (Germ.ofFun (w n A))⁻¹ := by rw [hr, hv, hw n A x hx]
        exact (Germ.coe_eq.mp he).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k h => (hx h).elim
    · filter_upwards [(hd x).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))]
        with n hn
      exact (hlen n x).eventually (gt_mem_nhds hn)
  obtain ⟨σ, hσ⟩ := exists_diagonal hμ C hC
  let a (x : G) (k : ℕ) := r (σ k) x k
  have hm : ∀ x y, Germ.ofFun (l := (ω : Filter ℕ)) (a (x * y)) =
      Germ.ofFun (a x) * Germ.ofFun (a y) := fun x y => Germ.coe_eq.mpr (hσ (.inl (x, y)))
  let ψ : G →* Germ (ω : Filter ℕ) Γ := MonoidHom.mk' (fun x => Germ.ofFun (a x)) hm
  have hs : ∀ x, ψ x ∈ sublinear P ω μ := by
    intro x
    refine (ofFun_mem_sublinear (x := a x)).mpr (tendsto_order.mpr ⟨?_, ?_⟩)
    · intro b hb
      filter_upwards [hμ.eventually_gt_atTop 0] with k hk
      exact hb.trans_le (div_nonneg (Nat.cast_nonneg _) hk.le)
    · intro b hb
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hb
      exact (hσ (.inr (.inr (m, x)))).mono fun k hk => lt_trans hk hm
  refine ⟨ψ.codRestrict _ hs, fun A hA => ⟨Germ.ofFun (fun k => w (σ k) ⟨A, hA⟩ k), ?_⟩⟩
  intro x hx
  rw [← hv]
  exact Germ.coe_eq.mpr ((hσ (.inr (.inl (⟨A, hA⟩, x)))).mono fun k hk => hk hx)

end MathlibExt.GroupTheory.Shortening.Internal
