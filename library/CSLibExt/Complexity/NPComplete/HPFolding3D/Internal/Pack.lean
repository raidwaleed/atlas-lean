/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Train
public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Unpack
import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Solid
import Mathlib.Tactic

/-!
# A packing gives a folding

The separators stand on the free edge at equal distances, and the items of a bin follow each other
in the gap above the separator of the same number.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open Finset

variable {u : ℕ}

private theorem Planes.not_detour {lo hi h : ℕ} {F : ℤ → ℤ → Prop} {z : ℤ} (hh : hi ≤ h)
    (hF : ∀ x t, F x t → 0 ≤ x ∧ 0 ≤ t ∧ ¬(x = 0 ∧ t = z)) (hz : 0 ≤ z ∧ z ≤ u + 1) {p : Point}
    (hp : Planes u lo hi F p) (hp' : Detour h z p) : False := by
  obtain ⟨h₁, h₂, ⟨h₃, h₄, h₅⟩ | h₃⟩ := hp
  · unfold Detour at hp'; omega
  · have := hF _ _ h₃
    unfold Detour at hp'
    omega

/- A region that contains all loops. -/
private def Outer (p : Point) : Prop := p.2.1 ≤ -2 ∨ p.2.2 ≤ -2

private theorem Shell.not_outer {m : ℕ} {E : Point → Prop} {p : Point} (hp : Shell m E p)
    (hp' : Outer p) : False := by
  have := hp.2
  unfold Outer at hp'
  omega

private theorem Detour.outer {h : ℕ} {z : ℤ} (hh : 2 ≤ h) {p : Point} (hp : Detour h z p) :
    Outer p := by
  unfold Detour at hp
  unfold Outer
  omega

private theorem Planes.outer {lo hi : ℕ} {F : ℤ → ℤ → Prop} {p : Point}
    (hp : Planes u lo hi F p) : Outer p := .inl hp.2.1

/- The items, the first long run and the separators, with all loops. Item `i` of the `N + 1` items
starts at the place `z i` of the free edge and has `k i` beads, and separator `j` starts at
`w j`. -/
private theorem walk (hu : 2 ≤ u) (he : u % 2 = 0) {N p far gap : ℕ} {z w : ℕ → ℤ} {k : ℕ → ℕ}
    (hk : ∀ i ≤ N, 0 < k i ∧ k i % 2 = 0) (hz : ∀ i ≤ N, 3 ≤ z i ∧ z i % 2 = 1 ∧ z i + k i ≤ u - 1)
    (hd : ∀ i j, i < j → j ≤ N → z i + k i ≤ z j ∨ z j + k j ≤ z i)
    (hw : ∀ i ≤ p, 1 ≤ w i ∧ w i ≤ u - 1) (hw₀ : w 0 = 1) (hwp : w p = u - 1)
    (hws : ∀ i < p, w (i + 1) = w i + (gap + 4 - 2 * (p + N + 9) : ℕ))
    (hgap : 2 * (p + N + 9) ≤ gap) (hfar : far = 2 * (p + N + 9) + 4 * (u + 2))
    (hzw : ∀ i ≤ N, ∀ j ≤ p, z i + k i ≤ w j ∨ w j + 2 ≤ z i) :
    ∃ R : Point → Prop, Route (u + 2)
      ((((((Data.word ((List.range N).map fun i => (k i, far)) ++ beads (k N)) ++
        List.replicate far false) ++ beads (3 * u + 2)) ++
          List.replicate (2 * (p + N + 9) + u) false) ++
            (Data.word ((List.range p).map fun _ => (2, gap)) ++ beads 2)) ++
              List.replicate (2 * (p + N + 9) + u) false)
      (0, -1, z 0) (u, -2, u + 1) R ∧
      ∀ p, R p → Shell (u + 2)
        (fun q => First u q ∨ (q.1 = 0 ∧ q.2.1 = 0 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ u)) p ∨ Outer p := by
  -- The items.
  have r₁ := train (u := u) (lo := p + 5) (g := far) (n := N) (z := z) (k := k) (by omega) hk
    (fun i hi => by have := hz i hi; omega) hd fun i hi => by
      have h₁ := hz i (by omega)
      have h₂ := hz (i + 1) hi
      have h₃ := hk i (by omega)
      exact ⟨(far + 3 - 2 * (p + 5 + i) - (z (i + 1) - (z i + k i - 1)).natAbs) / 2, by omega,
        by omega⟩
  have hN := hz N le_rfl
  have hkN := hk N le_rfl
  obtain ⟨x, hx, hfx⟩ : ∃ x : ℕ, 1 ≤ x ∧
      (far : ℤ) = 2 * (p + 5 + N : ℕ) + 2 * x + (z N + k N - 1) + 2 * u + 2 :=
    ⟨((far - 2 * (p + 5 + N : ℕ) - (z N + k N - 1) - 2 * u - 2) / 2).toNat, by omega, by omega⟩
  have taken {t : ℤ} (ht : Taken z k N t) : 3 ≤ t ∧ t ≤ u - 2 := by
    obtain ⟨i, hi, h⟩ := ht
    have := hz i hi
    omega
  have hF {x t : ℤ} (h : x = 0 ∧ Taken z k N t ∧ t ≠ z 0 ∧ t ≠ z N + k N - 1) :
      x = 0 ∧ 3 ≤ t ∧ t ≤ u - 2 ∧ t ≠ z N + k N - 1 :=
    ⟨h.1, (taken h.2.1).1, (taken h.2.1).2, h.2.2.2⟩
  have r₂ := r₁.append (detour (h := p + 5 + N) (by omega) hx hu (z := z N + k N - 1) (by omega)
    hfx) (by unfold Near; dsimp only; omega) (by
      rintro q (hq | hq) hq'
      · exact hq.not_outer (hq'.outer (by omega))
      · exact hq.not_detour le_rfl (fun x t h => by have := hF h; omega) (by omega) hq')
  -- The first long run.
  have r₃ := r₂.append (first_run hu he) (by unfold Near; dsimp only; omega) (by
    rintro q ((hq | hq) | hq) hq'
    · refine hq.disjoint (fun q h h' => ?_) hq'
      have := taken h.2.2
      have := h'.1
      omega
    · exact hq'.not_outer hq.outer
    · exact hq'.not_outer (hq.outer (by omega)))
  -- The loop to the first separator.
  have p₄ {q : Point} (hq : Loop u 3 (u, 0) (0, 1) q) :
      Planes u 3 4 (fun x t => (x = u ∧ t = 0) ∨ (x = 0 ∧ t = 1)) q :=
    hq.planes (by omega) le_rfl (by omega) (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
      (by dsimp only; omega) (by dsimp only; omega)
  have r₄ := r₃.append (loop_in (u := u) (h := 3) (x := p + N + 6) (n := 2 * (p + N + 9) + u)
    le_rfl (by omega) hu (by omega)) (by unfold Near; dsimp only; omega) (by
      rintro q (((hq | hq) | hq) | hq) hq' <;> replace hq' := p₄ hq'
      · exact hq.not_planes hq'
      · exact hq.disjoint (.inr (by omega)) (fun x t h => by have := hF h; omega)
          (fun x t h => by omega) (fun x t h h' => by have := hF h; omega) hq'
      · exact hq'.not_detour (by omega) (fun x t h => by omega) (by omega) hq
      · exact hq.not_planes hq')
  -- The separators.
  have mono (i j : ℕ) (hij : i < j) (hj : j ≤ p) : w i + 4 ≤ w j := by
    induction j, hij using Nat.le_induction with
    | base => have := hws i (by omega); change w i + 4 ≤ w (i + 1); omega
    | succ j hij ih => have := ih (by omega); have := hws j (by omega); omega
  have r₅' := train (u := u) (lo := 4) (g := gap) (n := p) (z := w) (k := fun _ => 2) (by omega)
    (fun i _ => by omega) (fun i hi => by have := hw i hi; omega)
    (fun i j hij hj => by have := mono i j hij hj; omega) fun i hi => by
      have := hws i hi
      exact ⟨p + N + 5 - i, by omega, by omega⟩
  have taken' {t : ℤ} (ht : Taken w (fun _ => 2) p t) : 1 ≤ t ∧ t ≤ u ∧ ¬Taken z k N t := by
    obtain ⟨j, hj, h⟩ := ht
    dsimp only at h
    have := hw j hj
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨i, hi, h'⟩
    have := hzw i hi j hj
    omega
  have last : Taken z k N (z N + k N - 1) := ⟨N, le_rfl, by omega⟩
  have r₅ := r₄.append r₅' (by rw [hw₀]; unfold Near; dsimp only; omega) (by
    rintro q ((((hq | hq) | hq) | hq) | hq) (hq' | hq')
    · exact hq.disjoint (fun q h h' => (taken' h'.2.2).2.2 h.2.2) hq'
    · exact hq.not_planes hq'
    · exact hq'.not_planes hq
    · exact hq.disjoint (.inr (by omega)) (fun x t h => by have := hF h; omega)
        (fun x t h => by have := taken' h.2.1; omega)
        (fun x t h h' => (taken' h'.2.1).2.2 h.2.1) hq'
    · exact hq'.not_outer (hq.outer (by omega))
    · refine hq'.not_detour (by omega) (fun x t h => ?_) (by omega) hq
      have := taken' h.2.1
      exact ⟨by omega, by omega, fun e => this.2.2 (e.2 ▸ last)⟩
    · refine hq.disjoint (fun q h h' => ?_) hq'
      have := taken' h'.2.2
      have := h.1
      omega
    · exact hq.not_planes hq'
    · exact hq'.not_planes (p₄ hq)
    · refine (p₄ hq).disjoint (.inl le_rfl) (fun x t h => by omega)
        (fun x t h => by have := taken' h.2.1; omega) (fun x t h h' => ?_) hq'
      have := h'.2.2.1
      omega)
  -- The loop to the second long run.
  have p₆ {q : Point} (hq : Loop u (p + 4) (0, u) (u, u + 1) q) :
      Planes u (p + 4) (p + 5) (fun x t => (x = 0 ∧ t = u) ∨ (x = u ∧ t = u + 1)) q :=
    hq.planes (by omega) le_rfl (by omega) (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)
      (by dsimp only; omega) (by dsimp only; omega)
  have r₆ := r₅.append (loop_out (u := u) (h := p + 4) (x := N + 5) (n := 2 * (p + N + 9) + u)
    (by omega) (by omega) hu (by omega)) (by rw [hwp]; unfold Near; dsimp only; omega) (by
      rintro q (((((hq | hq) | hq) | hq) | hq) | (hq | hq)) hq' <;> replace hq' := p₆ hq'
      · exact hq.not_planes hq'
      · exact hq.disjoint (.inr le_rfl) (fun x t h => by have := hF h; omega)
          (fun x t h => by omega) (fun x t h h' => by have := hF h; omega) hq'
      · exact hq'.not_detour (by omega) (fun x t h => by omega) (by omega) hq
      · exact hq.not_planes hq'
      · exact (p₄ hq).disjoint (.inl (by omega)) (fun x t h => by omega) (fun x t h => by omega)
          (fun x t h h' => by omega) hq'
      · exact hq.not_planes hq'
      · refine hq.disjoint (.inl (by omega)) (fun x t h => by have := taken' h.2.1; omega)
          (fun x t h => by omega) (fun x t h h' => ?_) hq'
        have : t ≠ w p + 2 - 1 := h.2.2.2
        omega)
  refine ⟨_, r₆, ?_⟩
  rintro q ((((((hq | hq) | hq) | hq) | hq) | (hq | hq)) | hq)
  · exact .inl (hq.mono fun q h => .inr ⟨h.1, h.2.1, by have := taken h.2.2; omega⟩)
  · exact .inr hq.outer
  · exact .inr (hq.outer (by omega))
  · exact .inl (hq.mono fun q h => .inl h)
  · exact .inr (p₄ hq).outer
  · exact .inl (hq.mono fun q h => .inr ⟨h.1, h.2.1, by have := taken' h.2.2; omega⟩)
  · exact .inr hq.outer
  · exact .inr (p₆ hq).outer

/- The other two long runs and the last stretch. -/
private theorem finish (hu : 2 ≤ u) (he : u % 2 = 0) {v : List Bool} {a : Point} {R : Point → Prop}
    (h : Route (u + 2) v a (u, -2, u + 1) R) (hR : ∀ p, R p → Shell (u + 2)
      (fun q => First u q ∨ (q.1 = 0 ∧ q.2.1 = 0 ∧ 1 ≤ q.2.2 ∧ q.2.2 ≤ u)) p ∨ Outer p) :
    ∃ F, Traces (u + 2) ((((((v ++ beads (3 * u + 2)) ++ List.replicate u false) ++
      beads (5 * u + 4)) ++ [false])) ++ List.replicate ((u + 2 + 4) * u ^ 2) true) F := by
  have r₁ := (h.mono hR).append (second_run hu he) (by unfold Near; dsimp only; omega) (by
    rintro q (hq | hq) hq'
    · refine hq.disjoint (fun q h h' => ?_) hq'
      unfold First at h
      unfold Second at h'
      omega
    · exact hq'.not_outer hq)
  -- The way over the back of the cube.
  have back : Route (u + 2) (List.replicate u false) (1, u + 2, 1) (1, u + 2, u)
      (fun p => p.1 = 1 ∧ p.2.1 = u + 2 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ u) := by
    have r := (Route.single (u + 2) (1, u + 2, 1) false (by simp [inside])).goZ false u (n := u - 1)
      (by omega) fun t ht => by
        simp only [Between, inside, decide_eq_false_iff_not, Prod.mk.injEq] at *
        omega
    convert r.mono ?_ using 1
    · rw [show u = 1 + (u - 1) by omega, List.replicate_add, Nat.add_sub_cancel_left]; rfl
    · rintro ⟨p₁, p₂, p₃⟩ hp
      simp only [Between, Prod.mk.injEq] at *
      omega
  have r₂ := r₁.append back (by unfold Near; dsimp only; omega) (by
    rintro q ((hq | hq) | hq) hq'
    · have := hq.1
      simp only [nearest, First] at this
      omega
    · unfold Outer at hq
      omega
    · have := hq.1
      simp only [nearest, Second] at this
      omega)
  have r₃ := r₂.append (third_run hu he) (by unfold Near; dsimp only; omega) (by
    rintro q (((hq | hq) | hq) | hq) hq'
    · refine hq.disjoint (fun q h h' => ?_) hq'
      unfold First at h
      unfold Third at h'
      omega
    · exact hq'.not_outer hq
    · refine hq.disjoint (fun q h h' => ?_) hq'
      unfold Second at h
      unfold Third at h'
      omega
    · have := hq'.1
      simp only [nearest, Third] at this
      omega)
  have r₄ := r₃.snoc (c := (u + 2, u, u)) false (by unfold Near; dsimp only; omega)
    (by simp only [inside, decide_eq_false_iff_not]; omega) (by
      rintro ((((hq | hq) | hq) | hq) | hq)
      · have := hq.1
        simp only [nearest, First] at this
        omega
      · unfold Outer at hq
        dsimp only at hq
        omega
      · have := hq.1
        simp only [nearest, Second] at this
        omega
      · dsimp only at hq
        omega
      · have := hq.1
        simp only [nearest, Third] at this
        omega)
  obtain ⟨b, hb⟩ := solid_run hu he
  have r₅ := r₄.append hb (by unfold Near; dsimp only; omega) (by
    intro q hq hq'
    have hin : nearest (u + 2) q = q := nearest_of_inside (by
      unfold Core at hq'
      simp only [inside, decide_eq_true_eq]
      omega)
    unfold Core at hq'
    rcases hq with ((((hq | hq) | hq) | hq) | hq) | rfl
    · have := hq.1
      rw [hin] at this
      unfold First at this
      omega
    · unfold Outer at hq
      omega
    · have := hq.1
      rw [hin] at this
      unfold Second at this
      omega
    · omega
    · have := hq.1
      rw [hin] at this
      unfold Third at this
      omega
    · dsimp only at hq'
      omega)
  exact r₅.traces

private theorem word_append (l l' : List (ℕ × ℕ)) :
    Data.word (l ++ l') = Data.word l ++ Data.word l' := List.flatMap_append

private theorem word_cons (b : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    Data.word (b :: l) = beads b.1 ++ (List.replicate b.2 false ++ Data.word l) := by
  rw [Data.word, List.flatMap_cons, List.append_assoc, ← Data.word]

/- **A packing gives a folding with the required number of contacts.** -/
theorem pack {d : Data} (hv : Valid d) (hp : Packs d) : ∃ F, Traces d.side d.chain F := by
  obtain ⟨g, hg, hb⟩ := hp
  have hu := inner_pos d
  have hsum : 0 < d.items.sum := hv.total ▸ Nat.mul_pos hv.bins hv.target_pos
  obtain ⟨N, hN⟩ : ∃ N, d.items.length = N + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [List.length_eq_zero_iff.mp h] at hsum
    simp at hsum
  have hH : d.depth = d.p + N + 9 := by unfold Data.depth; omega
  obtain ⟨c, hc⟩ : ∃ c, d.scale = 2 * c := ⟨d.depth + 2, by unfold Data.scale; ring⟩
  have hc₀ : 0 < c := by unfold Data.scale at hc; omega
  let a (i : ℕ) := d.items.getD i 0
  let pre (i : ℕ) := ∑ j ∈ (range i).filter (g · = g i), a j
  -- A bin with the separator below it takes `W` sites.
  let W := d.scale * d.target + 2
  have hW : 4 ≤ W := by
    have := Nat.mul_pos (show 0 < d.scale by omega) hv.target_pos
    have : 2 ∣ d.scale * d.target := Dvd.dvd.mul_right (by omega) _
    omega
  have hU : d.inner = d.p * W + 2 := by
    simp only [W]
    rw [Data.inner, hv.total]
    ring
  have he : d.inner % 2 = 0 := by
    rw [hU, show d.p * W + 2 = 2 * (d.p * (c * d.target + 1) + 1) by simp only [W]; rw [hc]; ring]
    omega
  have ha (i : ℕ) (hi : i < d.items.length) : 0 < a i := by
    simp only [a]
    rw [List.getD_eq_getElem _ _ hi]
    exact hv.pos _ (List.getElem_mem hi)
  have hpre (i j : ℕ) (hij : i < j) (hgij : g i = g j) : pre i + a i ≤ pre j := by
    simp only [pre]
    rw [add_comm, ← sum_insert (s := (range i).filter (g · = g i)) (a := i) (by simp)]
    refine sum_le_sum_of_subset fun l hl => ?_
    rcases mem_insert.mp hl with rfl | hl
    · exact mem_filter.mpr ⟨mem_range.mpr hij, hgij⟩
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans hij), h₂.trans hgij⟩
  have hfull (i : ℕ) (hi : i < d.items.length) : pre i + a i ≤ d.target := by
    rw [← hb (g i) (hg i hi)]
    simp only [pre]
    rw [add_comm, ← sum_insert (s := (range i).filter (g · = g i)) (a := i) (by simp)]
    refine sum_le_sum_of_subset fun l hl => ?_
    rcases mem_insert.mp hl with rfl | hl
    · exact mem_filter.mpr ⟨mem_range.mpr hi, rfl⟩
    · obtain ⟨h₁, h₂⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans hi), h₂⟩
  let z (i : ℕ) : ℕ := 3 + g i * W + d.scale * pre i
  have hend (i : ℕ) (hi : i < d.items.length) : z i + d.scale * a i ≤ g i * W + W + 1 := by
    have := Nat.mul_le_mul_left d.scale (hfull i hi)
    rw [mul_add] at this
    simp only [z, W] at *
    omega
  have hbin {b b' : ℕ} (h : b < b') : b * W + W ≤ b' * W := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right W h
  have hlow (i : ℕ) : g i * W + 3 ≤ z i := by simp only [z]; omega
  have hodd (i : ℕ) : z i % 2 = 1 := by
    rw [show z i = 2 * (g i * (c * d.target + 1) + c * pre i + 1) + 1 by
      simp only [z, W]; rw [hc]; ring]
    omega
  have hgap : d.gap = 2 * (d.p + N + 9) + W - 4 := by
    simp only [W]
    unfold Data.gap
    rw [hH]
    omega
  obtain ⟨R, hR, hRR⟩ := walk (N := N) (p := d.p) (far := d.far) (gap := d.gap)
    (z := fun i => (z i : ℤ)) (w := fun i => ((1 + i * W : ℕ) : ℤ)) (k := fun i => d.scale * a i)
    hu he
    (fun i hi => ⟨Nat.mul_pos (by omega) (ha i (by omega)), by
      rw [hc, mul_assoc]; omega⟩)
    (fun i hi => by
      have h₁ := hend i (by omega)
      have h₂ := hbin (hg i (by omega))
      have h₃ := hlow i
      have h₄ := hodd i
      omega)
    (fun i j hij hj => by
      rcases lt_trichotomy (g i) (g j) with h | h | h
      · have := hend i (by omega)
        have := hbin h
        have := hlow j
        omega
      · have := Nat.mul_le_mul_left d.scale (hpre i j hij h)
        rw [mul_add] at this
        simp only [z, h]
        omega
      · have := hend j (by omega)
        have := hbin h
        have := hlow i
        omega)
    (fun i hi => by
      have := Nat.mul_le_mul_right W hi
      omega)
    (by simp) (by omega)
    (fun i hi => by
      rw [add_mul, one_mul]
      omega)
    (by omega) (by unfold Data.far Data.side; rw [hH])
    (fun i hi j hj => by
      rcases Nat.lt_or_ge (g i) j with h | h
      · have := hend i (by omega)
        have := hbin h
        omega
      · have := Nat.mul_le_mul_right W h
        have := hlow i
        omega)
  obtain ⟨F, hF⟩ := finish hu he hR hRR
  refine ⟨F, ?_⟩
  convert hF using 1
  · rfl
  have h₁ : d.items.map (fun a => (d.scale * a, d.far)) =
      (List.range N).map (fun i => (d.scale * a i, d.far)) ++ [(d.scale * a N, d.far)] := by
    have h : d.items = (List.range (N + 1)).map a := by
      refine List.ext_getElem (by simp [hN]) fun i h h' => ?_
      simp [a, List.getElem?_eq_getElem h]
    conv_lhs => rw [h]
    rw [List.map_map, List.range_succ, List.map_append]
    rfl
  have h₂ : List.replicate d.p (2, d.gap) = (List.range d.p).map fun _ => (2, d.gap) := by simp
  have h₃ : d.entry = 2 * (d.p + N + 9) + d.inner := by rw [Data.entry, hH]
  rw [Data.chain, Data.blocks, h₁, h₂, h₃]
  simp only [word_append, word_cons, List.append_assoc]
  rfl

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
