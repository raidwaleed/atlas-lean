/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.CombineRefutations

/-!
# Local solutions and a classified receiver

Reduce and classify the receiving form before choosing a vertex in the diagram.
For the strong condition at two, do this for the halved equation and only then
double the received point. Thus the very same classified vector satisfies the
stronger condition on pairings.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

variable {A : Extension} {e : Receiver.Entry} {m : ℕ} {w l q : ℤ}

theorem classified_point (hc : e.check = true) (ha : A.T = e.stage.T)
    (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i) (hn : A.residual m w < 0)
    (hp : A.locallySoluble m w) (hl : 0 < l) (hcop : IsCoprime l A.T.det)
    (hdiv : l ^ 2 ∣ A.residual m w) : ∃ B ∈ e.family, A.carries m w l B := by
  have hcheck : Receiver.classified A.T e.family e.cert = true := by rw [ha]; exact hc
  have hd : (2 : ℤ) ∣ A.T.det := by
    have h := hcheck
    simp only [Receiver.classified, Bool.and_eq_true, decide_eq_true_eq, Receiver.det_eq] at h
    exact h.1.2
  have hv := Extension.rationalPoint_of_approximated (Extension.approximate ht hd hn hp)
  obtain ⟨_, h⟩ := Extension.receive_of_point ht he hd hv hl hcop hdiv
  obtain ⟨B, hb, hbound⟩ := h.reduce
  exact Receiver.classified_sound hb hbound e.family e.cert hcheck

theorem vertex_of_mem {D : Diagram} {B : Gram} (h : B ∈ D.entry.family) :
    ∃ i, D.form i = B := by
  rcases List.mem_cons.mp h with h | h
  · exact ⟨0, h.symm⟩
  obtain ⟨i, _, hi⟩ := Diagram.of_mem (D := D) h
  exact ⟨_, hi⟩

theorem classified_four {D : Diagram} (hc : D.entry.check = true) (ha : A.T = D.entry.stage.T)
    (ht : Dyadic.Form A.T q) (seed : Dyadic.Seed A.T) (seeds : Dyadic.Seeds A.T)
    (hn : A.residual m w < 0) (hg : Dyadic.Three (A.residual m w)) (hp : A.locallySoluble m w) :
    ∃ (i : ℕ) (y : Vec), Transit A m w (D.form i) y ∧ ∀ j, (4 : ℤ) ∣ (D.form i *ᵥ y) j := by
  obtain ⟨C,p,h⟩ := Dyadic.exists_half ht hg seed
  have ht' : Dyadic.Form C.T q := h.1.symm ▸ ht
  have hn' : C.residual 0 1 < 0 := by
    have := h.residual ht.1.isHermitian.isSymm
    omega
  obtain ⟨B, hB, hb⟩ := classified_point hc (h.1.trans ha) ht'.1 ht'.2.1 hn'
    (h.local ht seeds hp) (l := 1) zero_lt_one isCoprime_one_left (by simp)
  obtain ⟨i, rfl⟩ := vertex_of_mem (D := D) hB
  obtain ⟨_, _, hd, y, hy, hval, _⟩ := hb
  have hv : Point C 0 1 (D.form i) y := ⟨hy, hval⟩
  have hpar := (Dyadic.odd_point_start ht' hd hv).1
  have h2 : (2 : ℤ) ∣ A.T.det := by rw [ht.2.2.1]; exact dvd_mul_right _ _
  rw [h.1] at hd
  refine ⟨i, (2 : ℤ) • y, Transit.start ht.1.det_pos.ne' h2 hd (h.point ht hv), ?_⟩
  intro j
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have := hpar j
  omega

theorem marked_of_point (hd : A.T.det ≠ 0) (hu : A.uniqueMark w) (h : Returned A m w) :
    A.marked m w := by
  obtain ⟨y, ⟨P, a, _, hc, he, hz⟩, hy⟩ := h
  exact Extension.marked_of_return hd hu hc he hy hz

theorem direct_transfer {D : Diagram} (hc : D.entry.check = true) (hd : D.check = true)
    (ha : A.T = D.entry.stage.T) (ht : A.T.PosDef) (he : ∀ i, 2 ∣ A.T i i)
    (hn : A.residual m w < 0) (hp : A.locallySoluble m w) (hu : A.uniqueMark w)
    (hl : 0 < l) (hcop : IsCoprime l A.T.det) (hdiv : l ^ 2 ∣ A.residual m w)
    (hmem : l ∈ D.entry.stage.direct) : A.marked m w := by
  obtain ⟨B, hB, hb⟩ := classified_point hc ha ht he hn hp hl hcop hdiv
  apply marked_of_point ht.det_pos.ne' hu
  rcases List.mem_cons.mp hB with h | h
  · rw [h, ← ha] at hb
    obtain ⟨y, hy, hval, _⟩ := hb.2.2.2
    exact ⟨y, hy, hval⟩
  · exact Diagram.direct_return hd ha hmem h hb

end NumberTheory.QuadraticForms.Internal.Neighbour
