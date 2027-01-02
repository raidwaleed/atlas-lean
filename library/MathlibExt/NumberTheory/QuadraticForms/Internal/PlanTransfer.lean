/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.CanonicalExtension
public import MathlibExt.NumberTheory.QuadraticForms.Internal.CollectReceiver

/-!
# A sufficient condition for representing a target

A plan lists simultaneous tests, and may also allow a direct neighbour move at
two. A prime on the stage's direct list, coprime to the determinant, whose square
divides the residual can instead be used as a common divisor on the receiving
lattice. In each case the conclusion uses both local solubility and uniqueness
of the orbit of the mark.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour.Plan

def squareDivisor (S : Stage) (g : ℤ) : Prop :=
  ∃ l ∈ S.direct, 0 < l ∧ IsCoprime l S.T.det ∧ l ^ 2 ∣ g

def solves (P : Plan) (S : Stage) : Prop :=
  ∀ (A : Extension), A.T = S.T → A.T.PosDef → (∀ i, 2 ∣ A.T i i) →
    ∀ (m : ℕ) (w : ℤ), A.residual m w < 0 → A.locallySoluble m w → A.uniqueMark w →
      (squareDivisor S (A.residual m w) ∨ P.permits (A.residual m w)) → A.marked m w

def needsTwo (P : Plan) : Bool :=
  P.directTwo || P.rules.any (fun r => r.any fun s => s.natAbs == 2)

def dyadic (P : Plan) (D : Diagram) : Prop :=
  needsTwo P = true → D.checkedTwo = true ∧ D.entry.stage ∈ Dyadic.stagesAtTwo ∧
    (∃ q : ℤ, D.entry.stage.T.det = 2 * q ∧ IsCoprime 2 q) ∧
    (P.directTwo = true → near D = true)

variable {L : NetData} {P : Plan}

theorem solves_of_verified (h : P.verified L) (hc : L.diagram.entry.check = true)
    (htwo : P.dyadic L.diagram) : P.solves L.diagram.entry.stage := by
  intro A ha ht he m w hn hp hu hpass
  have hd : (2 : ℤ) ∣ A.T.det := by
    have hh := hc
    simp only [Receiver.Entry.check, Receiver.classified, Bool.and_eq_true, decide_eq_true_eq,
      Receiver.det_eq] at hh
    rw [ha]
    exact hh.1.2
  have avail (hh : P.needsTwo = true) : L.diagram.available 2 := by
    obtain ⟨hm, _, ⟨q, hq, ho⟩, _⟩ := htwo hh
    refine ⟨Nat.prime_two, h.2.1, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨hm, q, ?_, ?_, hq, ho⟩
    · rw [← ha]; exact ht
    · rw [← ha]; exact he
  rcases hpass with ⟨l, hl, hpos, hcop, hdiv⟩ | ⟨hdir, hg⟩ | ⟨r, hr, hq⟩
  · rw [← ha] at hcop
    exact direct_transfer hc h.1 ha ht he hn hp hu hpos hcop hdiv hl
  · have hh : P.needsTwo = true := by simp [needsTwo, hdir]
    obtain ⟨_, hmem, ⟨q, hq, ho⟩, hnear⟩ := htwo hh
    obtain ⟨hseed, hseeds⟩ := Dyadic.seeds_of_mem hmem
    rw [← ha] at hq hseed hseeds
    obtain ⟨i, z, hz, hf⟩ := classified_four hc ha ⟨ht, he, hq, ho⟩ hseed hseeds hn hg hp
    exact immediate ha hu (avail hh) (hnear hdir) hz hf
  · obtain ⟨B, hB, hb⟩ := classified_point hc ha ht he hn hp (l := 1) zero_lt_one
      isCoprime_one_left (by simp)
    obtain ⟨i, rfl⟩ := vertex_of_mem (D := L.diagram) hB
    obtain ⟨_, _, hdet, z, hl, hv, _⟩ := hb
    refine by_rule h ha hu hr ?_ hq (i := i) (z := z)
      (Transit.start ht.det_pos.ne' hd hdet ⟨hl, hv⟩)
    rintro ⟨s, hs, hs'⟩
    apply avail
    rw [needsTwo, Bool.or_eq_true]
    exact Or.inr (List.any_eq_true.mpr ⟨r, hr, List.any_eq_true.mpr ⟨s, hs, beq_iff_eq.mpr hs'⟩⟩)

theorem represents {S : Stage} (h : P.solves S) {A : Extension}
    (ha : A.T = S.T) (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i) {m : ℕ} {w : ℤ}
    (hn : A.residual m w < 0) (hp : A.locallySoluble m w) (hu : A.uniqueMark w)
    (hpass : squareDivisor S (A.residual m w) ∨ P.permits (A.residual m w)) : A.represents m := by
  have hmarked := h A ha ht he m w hn hp hu hpass
  obtain ⟨x, hx⟩ := A.value_of_marked ht.isHermitian.isSymm ht.det_pos.ne' m w hmarked
  exact ⟨x, w, hx⟩

end NumberTheory.QuadraticForms.Internal.Neighbour.Plan
