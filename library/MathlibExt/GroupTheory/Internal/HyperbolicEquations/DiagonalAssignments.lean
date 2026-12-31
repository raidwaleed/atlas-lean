/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CentralizerGrowth
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.DiagonalShrink
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LimitGerm

/-!
# Diagonal sublinear representations subject to centralizer constraints
-/

@[expose] public section

open Group.Generators (finite_centralizer_test)

open Set Filter Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {Γ G ι : Type*} [Group Γ] [Group G] {P : Group.Generators Γ ι} {δ : ℝ}
  {μ : ℕ → ℝ} {ω : Ultrafilter ℕ}

-- Centralizer conditions in the ultrapower transfer to the component groups.
theorem internal_centralizer [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (A : Set (Germ (ω : Filter ℕ) Γ)) :
    ∃ C : ℕ → Subgroup Γ, ∀ r : ℕ → Γ,
      Germ.ofFun r ∈ Subgroup.centralizer A ↔ ∀ᶠ k in ω, r k ∈ C k := by
  obtain ⟨s, hs⟩ := finite_centralizer_test hP (fun a : A => a.val)
  choose v hv using fun a : ↥s => show ∃ v : ℕ → Γ, Germ.ofFun v = a.val.val from
    Germ.inductionOn a.val.val fun v => ⟨v, rfl⟩
  refine ⟨fun k => Subgroup.centralizer (range fun a => v a k), fun r => ?_⟩
  have he : (∀ᶠ k in ω, r k ∈ Subgroup.centralizer (range fun a => v a k)) ↔
      ∀ a : ↥s, ∀ᶠ k in ω, Commute (v a k) (r k) := by
    rw [← eventually_all]
    exact eventually_congr (Eventually.of_forall fun k =>
      Subgroup.mem_centralizer_iff.trans (Set.forall_mem_range))
  rw [he, Subgroup.mem_centralizer_iff]
  constructor
  · intro h a
    have ht := h _ a.val.property
    rw [← hv a] at ht
    exact Germ.coe_eq.mp ht
  · intro h x hx
    refine hs _ (fun a ha => ?_) ⟨x, hx⟩
    have ht : Commute (Germ.ofFun (v ⟨a, ha⟩)) (Germ.ofFun r : Germ (ω : Filter ℕ) Γ) :=
      Germ.coe_eq.mpr (h ⟨a, ha⟩)
    rwa [hv] at ht

-- Choose one diagonal representation satisfying the countable constraints.
theorem diagonal_representations [Countable G] {H : Set (Subgroup G)} (hc : H.Countable)
    (hμ : Tendsto μ ω atTop) (ρ : G →* Germ (ω : Filter ℕ) Γ)
    (f : ℕ → G →* Germ (ω : Filter ℕ) Γ) (d : ℕ → G → ℝ)
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hf : ∀ n x, LengthLimit P ω μ (f n x) (d n x))
    (L : G → Germ (ω : Filter ℕ) Γ → Prop) (R : H → Germ (ω : Filter ℕ) Γ → Prop)
    (hl : ∀ x, ∃ T : ℕ → Γ → Prop, ∀ a : ℕ → Γ, L x (Germ.ofFun a) ↔ ∀ᶠ k in ω, T k (a k))
    (hr : ∀ A, ∃ T : ℕ → Γ → Prop, ∀ a : ℕ → Γ, R A (Germ.ofFun a) ↔ ∀ᶠ k in ω, T k (a k))
    (hu : ∀ n x, L x (f n x))
    (hw : ∀ n, ∀ A : H, ∃ c, R A c ∧ ∀ x ∈ A.val, f n x = c * ρ x * c⁻¹) :
    ∃ ψ : G →* sublinear P ω μ, (∀ x, L x (ψ x)) ∧
      ∀ A : H, ∃ c, R A c ∧ ∀ x ∈ A.val, (ψ x : Germ (ω : Filter ℕ) Γ) = c * ρ x * c⁻¹ := by
  have : Countable H := hc.to_subtype
  choose A hA using hl
  choose B hB using hr
  choose r he hlen using hf
  choose v hv using fun x => show ∃ v : ℕ → Γ, Germ.ofFun v = ρ x from
    Germ.inductionOn (ρ x) fun v => ⟨v, rfl⟩
  have hh (n : ℕ) (i : H) : ∃ w : ℕ → Γ, R i (Germ.ofFun w) ∧
      ∀ x ∈ i.val, f n x = Germ.ofFun w * ρ x * (Germ.ofFun w)⁻¹ := by
    obtain ⟨c, ht⟩ := hw n i
    obtain ⟨w, rfl⟩ := show ∃ w : ℕ → Γ, Germ.ofFun w = c from
      Germ.inductionOn c fun w => ⟨w, rfl⟩
    exact ⟨w, ht⟩
  choose w hR hconj using hh
  let T : G ⊕ H ⊕ (G × G) ⊕ (H × G) ⊕ (ℕ × G) → ℕ → ℕ → Prop
    | .inl x, n, k => A x k (r n x k)
    | .inr (.inl i), n, k => B i k (w n i k)
    | .inr (.inr (.inl (x, y))), n, k => r n (x * y) k = r n x k * r n y k
    | .inr (.inr (.inr (.inl (i, x)))), n, k =>
      x ∈ i.val → r n x k = w n i k * v x k * (w n i k)⁻¹
    | .inr (.inr (.inr (.inr (m, x)))), n, k =>
      (P.wordLength (r n x k) : ℝ) / μ k < 1 / (m + 1 : ℝ)
  have hT : ∀ i, ∀ᶠ n in atTop, ∀ᶠ k in ω, T i n k := by
    rintro (x | i | ⟨x, y⟩ | ⟨i, x⟩ | ⟨m, x⟩)
    · exact Eventually.of_forall fun n => (hA x _).mp (by rw [he]; exact hu n x)
    · exact Eventually.of_forall fun n => (hB i _).mp (hR n i)
    · refine Eventually.of_forall fun n => ?_
      have hh : Germ.ofFun (l := (ω : Filter ℕ)) (r n (x * y)) =
          (Germ.ofFun (r n x)) * Germ.ofFun (r n y) := by rw [he, he, he, map_mul]
      exact Germ.coe_eq.mp hh
    · refine Eventually.of_forall fun n => ?_
      by_cases hx : x ∈ i.val
      · have hh : Germ.ofFun (l := (ω : Filter ℕ)) (r n x) =
            Germ.ofFun (w n i) * Germ.ofFun (v x) * (Germ.ofFun (w n i))⁻¹ := by
          rw [he, hv, hconj n i x hx]
        exact (Germ.coe_eq.mp hh).mono fun k hk _ => hk
      · exact Eventually.of_forall fun k h => (hx h).elim
    · filter_upwards [(hd x).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)))]
        with n hn
      exact (hlen n x).eventually (gt_mem_nhds hn)
  obtain ⟨σ, hσ⟩ := exists_diagonal hμ T hT
  let a (x : G) (k : ℕ) := r (σ k) x k
  have hm : ∀ x y, Germ.ofFun (l := (ω : Filter ℕ)) (a (x * y)) =
      Germ.ofFun (a x) * Germ.ofFun (a y) := fun x y =>
    Germ.coe_eq.mpr (hσ (.inr (.inr (.inl (x, y)))))
  let ψ : G →* Germ (ω : Filter ℕ) Γ := MonoidHom.mk' (fun x => Germ.ofFun (a x)) hm
  have hs : ∀ x, ψ x ∈ sublinear P ω μ := by
    intro x
    refine (ofFun_mem_sublinear (x := a x)).mpr (tendsto_order.mpr ⟨?_, ?_⟩)
    · intro b hb
      filter_upwards [hμ.eventually_gt_atTop 0] with k hk
      exact hb.trans_le (div_nonneg (Nat.cast_nonneg _) hk.le)
    · intro b hb
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hb
      exact (hσ (.inr (.inr (.inr (.inr (m, x)))))).mono fun k hk => lt_trans hk hm
  refine ⟨ψ.codRestrict _ hs, fun x => (hA x (a x)).mpr (hσ (.inl x)), fun i =>
    ⟨Germ.ofFun (fun k => w (σ k) i k), (hB i _).mpr (hσ (.inr (.inl i))), fun x hx => ?_⟩⟩
  rw [← hv]
  exact Germ.coe_eq.mpr ((hσ (.inr (.inr (.inr (.inl (i, x)))))).mono fun k hk => hk hx)

end MathlibExt.GroupTheory.Shortening.Internal
