/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Separation.NiemytzkiTrace
import MathlibExt.Topology.PrescribedBaireOneLocus
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-! # Closed neighborhoods and continuous separation of boundary marks -/

public noncomputable section

open Filter Set Topology TopologicalSpace

namespace Niemytzki

local notation "H" => ℝ × Ioi (0 : ℝ)
local notation "P" => WithTopology (ℝ ⊕ H) topology
local notation "mark" => (fun a : ℝ ↦ WithTopology.toTopology topology (Sum.inl a))

-- The disjoint Gδ sets G and J are the zero sets of functions f, k ≥ 0, which are the limits of
-- decreasing sequences u, v of continuous functions. As 0 < f + k ≤ u n + v n, the quotient
-- f / (f + k) is Baire one, being the limit of u n / (u n + v n). It is 0 on G and 1 on J.
private lemma binary_separator {G J : Set ℝ} (g : IsGδ G) (j : IsGδ J) (dj : Disjoint G J) :
    ∃ h : ℝ → ℝ, IsBaireOne h ∧ EqOn h 0 G ∧ EqOn h 1 J := by
  obtain ⟨f, u, _, uc, um, ui, ul, fz⟩ :=
    (MathlibExt.BaireLoci.isGdelta_iff_zeroSet_decreasing_limit G).mp g
  obtain ⟨k, v, _, vc, vm, vi, vl, kz⟩ :=
    (MathlibExt.BaireLoci.isGdelta_iff_zeroSet_decreasing_limit J).mp j
  have pos (x : ℝ) : 0 < f x + k x := by
    have f₀ : 0 ≤ f x := ge_of_tendsto' (ul x) fun n ↦ (ui n x).1
    have k₀ : 0 ≤ k x := ge_of_tendsto' (vl x) fun n ↦ (vi n x).1
    refine (add_nonneg f₀ k₀).lt_of_ne' fun e ↦ ?_
    obtain ⟨hf, hk⟩ := (add_eq_zero_iff_of_nonneg f₀ k₀).mp e
    exact disjoint_left.mp dj ((fz x).mp hf) ((kz x).mp hk)
  have above (n : ℕ) (x : ℝ) : f x + k x ≤ u n x + v n x :=
    add_le_add (Antitone.le_of_tendsto (fun _ _ le ↦ um le x) (ul x) n)
      (Antitone.le_of_tendsto (fun _ _ le ↦ vm le x) (vl x) n)
  refine ⟨fun x ↦ f x / (f x + k x), ⟨fun n x ↦ u n x / (u n x + v n x), fun n ↦
    (uc n).div ((uc n).add (vc n)) fun x ↦ ((pos x).trans_le (above n x)).ne',
    fun x ↦ (ul x).div ((ul x).add (vl x)) (pos x).ne'⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [(fz x).mpr hx]
  · have e := (kz x).mpr hx
    simpa [e] using div_self (pos x).ne'

/-- **Closed neighborhoods of boundary marks versus functional separation.**

For two sets of real boundary labels, the following conditions are equivalent: the
marked sets in the Niemytzki plane have open neighborhoods with disjoint closures;
a continuous real function on the whole plane is zero on the first marked set and one
on the second; the two label sets lie in disjoint ordinary real $G_\delta$ sets.

Source: The separation equivalences are derived here. W. Bielas,
[*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707), abstract
only, for tangent-disc terminology. -/
theorem closed_marks (A B : Set ℝ) :
    ((∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ mark '' A ⊆ U ∧ mark '' B ⊆ V ∧
      Disjoint (closure U) (closure V)) ↔
      ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint G J) ∧
    ((∃ F : C(P, ℝ), EqOn (F ∘ mark) 0 A ∧ EqOn (F ∘ mark) 1 B) ↔
      ∃ G J : Set ℝ, IsGδ G ∧ IsGδ J ∧ A ⊆ G ∧ B ⊆ J ∧ Disjoint G J) := by
  have forward {U V : Set P} (ou : IsOpen U) (ov : IsOpen V) (au : mark '' A ⊆ U)
      (bv : mark '' B ⊆ V) (dis : Disjoint (closure U) (closure V)) :=
    And.intro (closure_trace ou) (And.intro (closure_trace ov) (And.intro
      (show A ⊆ mark ⁻¹' closure U from fun x h ↦ subset_closure (au ⟨x, h, rfl⟩)) (And.intro
      (show B ⊆ mark ⁻¹' closure V from fun x h ↦ subset_closure (bv ⟨x, h, rfl⟩))
      (dis.preimage mark))))
  have lift {G J : Set ℝ} (g : IsGδ G) (j : IsGδ J) (a : A ⊆ G) (b : B ⊆ J) (dj : Disjoint G J) :
      ∃ F : C(P, ℝ), EqOn (F ∘ mark) 0 A ∧ EqOn (F ∘ mark) 1 B := by
    obtain ⟨h, one, zero, one'⟩ := binary_separator g j dj; obtain ⟨F, eq⟩ := (trace_iff h).mpr one
    exact ⟨F, fun x hx ↦ (eq x).trans (zero (a hx)), fun x hx ↦ (eq x).trans (one' (b hx))⟩
  have apart {F : C(P, ℝ)} (z : EqOn (F ∘ mark) 0 A) (o : EqOn (F ∘ mark) 1 B) :
      ∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ mark '' A ⊆ U ∧ mark '' B ⊆ V ∧
        Disjoint (closure U) (closure V) := by
    refine ⟨F ⁻¹' Iio (1 / 3), F ⁻¹' Ioi (2 / 3), isOpen_Iio.preimage F.continuous,
      isOpen_Ioi.preimage F.continuous, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; change F (mark x) < 1 / 3; rw [show F (mark x) = 0 from z hx]; norm_num
    · rintro _ ⟨x, hx, rfl⟩; change 2 / 3 < F (mark x); rw [show F (mark x) = 1 from o hx]; norm_num
    · exact (disjoint_left.mpr fun x (h : F x ≤ 1 / 3) (k : 2 / 3 ≤ F x) ↦ by linarith).mono
        (closure_minimal (preimage_mono Iio_subset_Iic_self) (isClosed_Iic.preimage F.continuous))
        (closure_minimal (preimage_mono Ioi_subset_Ici_self) (isClosed_Ici.preimage F.continuous))
  refine ⟨⟨fun ⟨_, _, u, v, a, b, d⟩ ↦ ⟨_, _, forward u v a b d⟩, fun ⟨_, _, g, j, a, b, d⟩ ↦ ?_⟩,
    ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨_, _, g, j, a, b, d⟩ ↦ lift g j a b d⟩⟩
  · obtain ⟨_, z, o⟩ := lift g j a b d; exact apart z o
  · rename_i F z o; obtain ⟨_, _, u, v, a, b, d⟩ := apart z o; exact ⟨_, _, forward u v a b d⟩

/-- **Two dense countable colors force a dense set of common adherence.**

Let two disjoint countable sets of boundary labels both be dense in the ordinary real
line. Their marked points in the Niemytzki plane admit disjoint open neighborhoods.
Yet for every pair of open neighborhoods of the respective colors, the boundary labels
belonging to both closures form a dense $G_\delta$ set in the ordinary real line.

Source: Derived here. W. Bielas, [*On some modifications of the Niemytzki plane*](https://arxiv.org/abs/2506.01707),
abstract only, for tangent-disc terminology. -/
theorem dense_marks {A B : Set ℝ} (a : A.Countable) (b : B.Countable) (d : Disjoint A B)
    (da : Dense A) (db : Dense B) : SeparatedNhds (mark '' A) (mark '' B) ∧
      ∀ U V : Set P, IsOpen U → IsOpen V → mark '' A ⊆ U → mark '' B ⊆ V →
        Dense (mark ⁻¹' (closure U ∩ closure V)) ∧ IsGδ (mark ⁻¹' (closure U ∩ closure V)) := by
  refine ⟨(open_marks ..).1.mpr ⟨Bᶜ, Aᶜ, b.isGδ_compl, a.isGδ_compl, d.subset_compl_right,
    d.symm.subset_compl_right, disjoint_compl_right, disjoint_compl_right⟩, ?_⟩
  intro U V ou ov au bv
  have du : Dense (mark ⁻¹' closure U) := da.mono fun x h ↦ subset_closure (au ⟨x, h, rfl⟩)
  have dv : Dense (mark ⁻¹' closure V) := db.mono fun x h ↦ subset_closure (bv ⟨x, h, rfl⟩)
  exact ⟨du.inter_of_Gδ (closure_trace ou) (closure_trace ov) dv,
    (closure_trace ou).inter (closure_trace ov)⟩

end Niemytzki
