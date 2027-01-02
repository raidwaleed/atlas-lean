/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.UnsafeUnitigs

/-!
# A repeat-boundary loss produces a misassembled unitig

With `k = 3`, the two reads of the same synthetic string `ACGGCATCGGCT` cover opposite ends of
its two copies of `CGGC`. The missing `TCG` and `GCA` remove the competing neighbors of the
repeat. Its full-graph maximal unitig lies properly inside a read-graph maximal unitig whose
spelling occurs neither in a sequenced segment nor in the whole string.

Source: derived here to illustrate A. Rahman and P. Medvedev, *Assembler artifacts include
misassembly because of unsafe unitigs and underassembly because of bidirected graphs*, Genome
Research 32 (2022), 1746–1753, https://doi.org/10.1101/gr.276601.122, Figure 3A–B and Methods,
“Safety of unitigs”. The source does not give this synthetic word or these read intervals.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Bioinformatics.Assembly.UnsafeUnitigs

open CompactedDeBruijn (deBruijnAdj inDeg outDeg)
open DeBruijn (spell)
open DeBruijnJunctions (vertices)

private abbrev genome : List (Fin 4) := [0, 1, 2, 2, 1, 0, 3, 1, 2, 2, 1, 3]
private abbrev reads : Finset (ℕ × ℕ) := {(0, 5), (7, 12)}
private abbrev repeatWalk : List (List (Fin 4)) := [[1, 2, 2], [2, 2, 1]]
private abbrev readWalk : List (List (Fin 4)) := [[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]]
private abbrev fullKmers : Finset (List (Fin 4)) :=
  {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 0], [1, 0, 3], [0, 3, 1], [3, 1, 2], [2, 1, 3]}
private abbrev observedKmers : Finset (List (Fin 4)) :=
  {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]}

private theorem covered_left : IsCoveredInterval reads 3 (0, 5) :=
  ⟨[(0, 5)], by decide, by decide, rfl, rfl⟩

private theorem covered_right : IsCoveredInterval reads 3 (7, 12) :=
  ⟨[(7, 12)], by decide, by decide, rfl, rfl⟩

private theorem not_covered_across_gap : ¬IsCoveredInterval reads 3 (0, 12) := by
  intro h
  obtain ⟨r, hr, hl, hu⟩ := h.exists_read (by decide) (p := 4) (by decide) (by decide)
  exact (by decide : ∀ r ∈ reads, ¬(r.1 ≤ 4 ∧ 4 + 3 ≤ r.2)) r hr ⟨hl, hu⟩

private theorem endpoint_cases {I : ℕ × ℕ}
    (h : I.1 ∈ reads.image Prod.fst ∧ I.2 ∈ reads.image Prod.snd) :
    I = (0, 12) ∨ I = (7, 5) ∨ I = (0, 5) ∨ I = (7, 12) := by
  rcases I with ⟨a, b⟩
  have he : (a = 0 ∨ a = 7) ∧ (b = 5 ∨ b = 12) := by simpa [reads] using h
  rcases he with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

private theorem sequenced_iff_mem (I : ℕ × ℕ) : IsSequencedInterval reads 3 I ↔ I ∈ reads := by
  constructor
  · intro h
    rcases endpoint_cases h.1.mem_images with rfl | rfl | rfl | rfl
    · exact (not_covered_across_gap h.1).elim
    · have := h.2 (0, 5) covered_left (by decide) le_rfl
      contradiction
    · decide
    · decide
  · intro h
    simp only [reads, Finset.mem_insert, Finset.mem_singleton] at h
    refine ⟨h.elim (fun e => e.symm ▸ covered_left) (fun e => e.symm ▸ covered_right), ?_⟩
    intro J hJ
    rcases endpoint_cases hJ.mem_images with rfl | rfl | rfl | rfl
    · exact (not_covered_across_gap hJ).elim
    all_goals rcases h with rfl | rfl <;> decide

private theorem segments_exact :
    sequencedSegments genome reads 3 = ({[0, 1, 2, 2, 1], [1, 2, 2, 1, 3]} :
      Finset (List (Fin 4))) := by
  trans reads.image (window genome)
  · ext S
    simp only [mem_sequencedSegments, sequenced_iff_mem, Finset.mem_image]
  · decide

private theorem maximal_of_end_degrees {α : Type*} [DecidableEq α]
    {K : Finset (List α)} {w : List (List α)} {u v : List α}
    (hw : IsUnitig K w) (hu : w[0]? = some u) (hv : w[w.length - 1]? = some v)
    (hi : inDeg K u ≠ 1) (ho : outDeg K v ≠ 1) : IsMaximalUnitig K w := by
  refine ⟨hw, ?_⟩
  rintro w' hw' ⟨l, r, rfl⟩
  have hwpos := List.length_pos_iff.mpr hw.1.1
  have hl : l = [] := by
    by_contra hne
    refine hi (hw'.2.2.1 l.length (by simp; omega) (List.length_pos_iff.mpr hne) u ?_)
    rw [Option.mem_def, List.getElem?_append_left (by simp; omega : l.length < (l ++ w).length),
      List.getElem?_append_right le_rfl, Nat.sub_self, hu]
  simp only [hl, List.nil_append] at hw' ⊢
  by_cases hr : r = []
  · simp [hr]
  have := List.length_pos_iff.mpr hr
  refine (ho (hw'.2.2.2 (w.length - 1) (by simp; omega) v ?_)).elim
  rw [Option.mem_def, List.getElem?_append_left (by omega : w.length - 1 < w.length), hv]

/-- **An unsafe repeat-boundary splice.** Use `A,C,G,T = 0,1,2,3`, `k = 3`, and the reads
`[0,5)` and `[7,12)` of `X = ACGGCATCGGCT`. Their maximal sequenced segments are `ACGGC` and
`CGGCT`. The repeat `CGGC` occurs at `[1,5)` and `[7,11)`. The full and measured graphs have the
`3`-mer sets `K` and `K'` displayed below. The competing neighbor `TCG` into `CGG` and `GCA`
out of `GGC` are in the full set but not the measured set. The two repeat ends have in- and
out-degree respectively `2` in the full graph and `1` in the measured graph.

The repeat walk `(CGG,GGC)` is maximal in the full graph and is a proper subwalk of the measured
maximal walk `(ACG,CGG,GGC,GCT)`. The longer walk is not a unitig in the full graph. Its spelling
`ACGGCT` is unsafe for the sequenced segments and is not a substring of the entire `X`.

Source: derived here, illustrating A. Rahman and P. Medvedev, Genome Research 32 (2022),
1746–1753, https://doi.org/10.1101/gr.276601.122, Figure 3A–B and Methods, “Safety of unitigs”. -/
theorem repeatBoundaryMisassembly :
    let X : List (Fin 4) := [0, 1, 2, 2, 1, 0, 3, 1, 2, 2, 1, 3]
    let R : Finset (ℕ × ℕ) := {(0, 5), (7, 12)}
    let S := sequencedSegments X R 3
    let K := vertices {X} 3
    let K' := vertices S 3
    let ψ : List (List (Fin 4)) := [[1, 2, 2], [2, 2, 1]]
    let w : List (List (Fin 4)) := [[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]]
    S = {[0, 1, 2, 2, 1], [1, 2, 2, 1, 3]} ∧
      window X (1, 5) = spell ψ ∧ window X (7, 11) = spell ψ ∧
      K = {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 0], [1, 0, 3], [0, 3, 1], [3, 1, 2], [2, 1, 3]} ∧
      K' = {[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]} ∧
      [3, 1, 2] ∈ K \ K' ∧ [2, 1, 0] ∈ K \ K' ∧
      deBruijnAdj K [3, 1, 2] [1, 2, 2] ∧ deBruijnAdj K [2, 2, 1] [2, 1, 0] ∧
      inDeg K [1, 2, 2] = 2 ∧ outDeg K [2, 2, 1] = 2 ∧
      inDeg K' [1, 2, 2] = 1 ∧ outDeg K' [2, 2, 1] = 1 ∧
      IsMaximalUnitig K ψ ∧ IsMaximalUnitig K' w ∧ ψ <:+: w ∧ ψ ≠ w ∧
      ¬IsUnitig K w ∧ spell w = [0, 1, 2, 2, 1, 3] ∧ IsUnsafe S w ∧ ¬spell w <:+: X := by
  have hFull : vertices {genome} 3 = fullKmers := by decide
  have hObserved : vertices (sequencedSegments genome reads 3) 3 = observedKmers := by
    rw [segments_exact]
    decide
  have hRepeat : IsMaximalUnitig fullKmers repeatWalk :=
    maximal_of_end_degrees (u := [1, 2, 2]) (v := [2, 2, 1])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRead : IsMaximalUnitig observedKmers readWalk :=
    maximal_of_end_degrees (u := [0, 1, 2]) (v := [2, 1, 3])
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hUnsafe : IsUnsafe (sequencedSegments genome reads 3) readWalk := by
    rw [segments_exact]
    decide
  dsimp only
  change _ ∧ _ ∧ _ ∧ vertices {genome} 3 = fullKmers ∧
    vertices (sequencedSegments genome reads 3) 3 = observedKmers ∧ _
  refine ⟨segments_exact, by decide, by decide, hFull, hObserved, ?_⟩
  rw [hFull, hObserved]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hRepeat, hRead, by decide, by decide, by decide, by decide, hUnsafe, by decide⟩

end Cslib.Bioinformatics.Assembly.UnsafeUnitigs
