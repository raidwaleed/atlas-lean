/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MarkedPairProjection
public import Domains.Biology.Phylogenetics.GenealogyNormalization
import all Domains.Biology.Phylogenetics.MarkedPairProjection
import all Domains.Biology.Phylogenetics.GenealogyNormalization

/-!
**Marked paths in a coalescent forest.** The path accumulated by two sampled labels counts
exactly the branches that carry one of the labels but not both. Merging two roots preserves
the length accumulated so far. Extending the forest continues both marked paths up to their
first common ancestor, and neither path above that ancestor.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; marked-path computation.
-/

public noncomputable section

open Finset Real MeasureTheory ProbabilityTheory
open Domains.Biology.Phylogenetics.StochasticFarris
open Domains.Biology.Phylogenetics.MarkedPairProjection
open Domains.Biology.Phylogenetics.MetalAncestralSignal
open Domains.Biology.Phylogenetics.GenealogyNormalization
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)

namespace Domains.Biology.Phylogenetics.ForestPairSignal

private theorem rearrange {T : Type*} (l : List T) (a b : Fin l.length) (hab : a ≠ b) :
    l.Perm (l.get a :: l.get b ::
      (l.zipIdx.filter fun z ↦ z.2 != a.val && z.2 != b.val).map Prod.fst) := by
  classical
  have hmem (i : Fin l.length) : (l.get i, i.val) ∈ l.zipIdx := by
    have hi : i.val < l.zipIdx.length := by simp
    simpa only [List.get_eq_getElem, List.getElem_zipIdx, Nat.zero_add] using List.getElem_mem hi
  have hnd : l.zipIdx.Nodup := List.Nodup.of_map Prod.snd (by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']; exact List.nodup_range)
  have hdiff : (l.get b, b.val) ≠ (l.get a, a.val) :=
    fun h ↦ hab (Fin.ext (congrArg Prod.snd h).symm)
  have h₂ : (l.get b, b.val) ∈ l.zipIdx.erase (l.get a, a.val) := by
    rw [hnd.erase_eq_filter]
    exact List.mem_filter.mpr ⟨hmem b, bne_iff_ne.mpr hdiff⟩
  have perm := (List.perm_cons_erase (hmem a)).trans
    (List.Perm.cons _ (List.perm_cons_erase h₂))
  rw [(hnd.erase _).erase_eq_filter, hnd.erase_eq_filter, List.filter_filter] at perm
  have hfilter := List.filter_congr (l := l.zipIdx) (p := fun z ↦
      z != (l.get b, b.val) && z != (l.get a, a.val))
    (q := fun z ↦ z.2 != a.val && z.2 != b.val) (by
      rintro ⟨v, i⟩ hv
      have hvi := List.mem_zipIdx hv
      simp only [Nat.zero_add, Nat.sub_zero] at hvi
      have hpair (j : Fin l.length) : (v, i) = (l.get j, j.val) ↔ i = j.val := by
        constructor
        · exact congrArg Prod.snd
        · intro h
          subst i
          exact Prod.ext hvi.2.2 rfl
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hpair, and_comm])
  rw [hfilter] at perm
  simpa [List.zipIdx_map_fst] using perm.map Prod.fst

/-- **A symmetric sum through one forest merger.** If a root statistic $v$ adds at the
new binary node, its sum over the forest is unchanged by merging any two distinct roots.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2; the forest update preserves additive statistics. -/
theorem coalesce_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (l : List (GeneTree n))
    (e : Fin l.length × Fin l.length) (he : e ∈ rootPairs l.length) (v : GeneTree n → M)
    (hv : v (0, BranchLengthTree.node (l.get e.1).1 (l.get e.1).2 (l.get e.2).1 (l.get e.2).2) =
      v (l.get e.1) + v (l.get e.2)) : ((coalesce l e).map v).sum = (l.map v).sum := by
  have hp := ((rearrange l e.1 e.2 ((mem_filter.mp he).2 : e.1 < e.2).ne).map v).sum_eq
  delta coalesce
  simp only [List.map_cons, List.sum_cons, hv] at hp ⊢
  rw [hp, add_assoc]

open scoped Classical in
private def flag {n : ℕ} (x y : Fin n) (T : BranchLengthTree (Fin n)) : ℝ :=
  if carries x (0, T) ↔ carries y (0, T) then 0 else 1

private def inside {n : ℕ} (x y : Fin n) : BranchLengthTree (Fin n) → ℝ
  | .leaf _ => 0
  | .node u g v h => (u * flag x y g + inside x y g) + (v * flag x y h + inside x y h)

open scoped Classical in
private theorem flag_eq {n : ℕ} (x y : Fin n) (T : BranchLengthTree (Fin n)) :
    flag x y T = if carries x (0, T) ↔ carries y (0, T) then 0 else 1 := rfl

private theorem inside_leaf {n : ℕ} (x y v : Fin n) : inside x y (.leaf v) = 0 := rfl

private theorem inside_node {n : ℕ} (x y : Fin n) (a b : ℝ) (L R : BranchLengthTree (Fin n)) :
    inside x y (.node a L b R) = (a * flag x y L + inside x y L) +
      (b * flag x y R + inside x y R) := rfl

private def tipLength {n : ℕ} (x y : Fin n) (g : GeneTree n) : ℝ :=
  g.1 * flag x y g.2 + inside x y g.2

/-- **Accumulated marked path.** For a forest $L$ of extended gene trees and labels $x,y$,
$D(L)$ sums the lengths of all edges with just one of $x,y$ below them, including incoming
edges of roots. Edges above a common ancestor do not contribute.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def pathLength {n : ℕ} (x y : Fin n) (l : List (GeneTree n)) : ℝ :=
  (l.map (tipLength x y)).sum

/-- **The merger does not change the path already accrued.** Forming a node rearranges
existing edges and gives the new node an incoming edge of length zero, so $D(L')=D(L)$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
theorem coalesce_pathLength {n : ℕ} (x y : Fin n) (l : List (GeneTree n))
    (e : Fin l.length × Fin l.length) (he : e ∈ rootPairs l.length) :
    pathLength x y (coalesce l e) = pathLength x y l := by
  apply coalesce_sum _ _ he
  delta tipLength
  simp only [zero_mul, zero_add, inside]

private theorem singleton_path {n : ℕ} (x y : Fin n) (g : GeneTree n) :
    pathLength x y [g] = g.1 * flag x y g.2 + inside x y g.2 := by
  delta pathLength tipLength
  simp

private theorem sum_by_index {M T : Type*} [AddCommMonoid M] (l : List T) (f : T → M) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

open scoped Classical in
private def ownerCount {n : ℕ} (x : Fin n) (l : List (GeneTree n)) : ℕ :=
  (l.map (fun g ↦ if carries x g then 1 else 0)).sum

private theorem owner {n : ℕ} {x : Fin n} {l : List (GeneTree n)} (h : ownerCount x l = 1) :
    ∃ i, ∀ j, carries x (l.get j) ↔ j = i := by
  classical
  delta ownerCount at h
  rw [sum_by_index, sum_boole, Nat.cast_id, card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j ↦ ?_⟩
  calc
    carries x (l.get j) ↔ j ∈ univ.filter (fun b ↦ carries x (l.get b)) := by simp
    _ ↔ j = i := by rw [hi, mem_singleton]

private theorem owners_after_join {n : ℕ} {x : Fin n} {l : List (GeneTree n)}
    (hx : ownerCount x l = 1) {e : Fin l.length × Fin l.length} (he : e ∈ rootPairs l.length) :
    ownerCount x (coalesce l e) = 1 := by
  classical
  obtain ⟨i, hi⟩ := owner hx
  rw [← hx]
  apply coalesce_sum _ _ he
  have hne : e.1 ≠ e.2 := ((mem_filter.mp he).2 : e.1 < e.2).ne
  simp only [MarkedPairProjection.carries_join, hi]
  split_ifs <;> omega

/-- **Marked lineages have joined.** A forest $L$ is in the joined state when a single root
in $L$ carries both sampled labels $x,y$, that is, their gene-tree merger has occurred.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal], §2. -/
def joined {n : ℕ} (x y : Fin n) (l : List (GeneTree n)) : Prop :=
  ∃ g ∈ l, carries x g ∧ carries y g

private theorem joined_indices {n : ℕ} {x y : Fin n} {l : List (GeneTree n)} {i j : Fin l.length}
    (hx : ∀ v, carries x (l.get v) ↔ v = i) (hy : ∀ v, carries y (l.get v) ↔ v = j) :
    joined x y l ↔ i = j := by
  constructor
  · rintro ⟨g, hg, hgx, hgy⟩
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hg
    exact ((hx u).mp hgx).symm.trans ((hy u).mp hgy)
  · rintro rfl
    exact ⟨_, List.get_mem l i, (hx i).mpr rfl, (hy i).mpr rfl⟩

private theorem preserve_joined {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (hxy : joined x y l) {e : Fin l.length × Fin l.length} (he : e ∈ rootPairs l.length) :
    joined x y (coalesce l e) := by
  obtain ⟨g, h, hx, hy⟩ := hxy
  have hperm := rearrange l e.1 e.2 ((mem_filter.mp he).2 : e.1 < e.2).ne
  rcases List.mem_cons.mp (hperm.mem_iff.mp h) with rfl | hrest
  · exact ⟨_, List.mem_cons_self, carries_join.mpr (Or.inl hx), carries_join.mpr (Or.inl hy)⟩
  · rcases List.mem_cons.mp hrest with rfl | hrest
    · exact ⟨_, List.mem_cons_self, carries_join.mpr (Or.inr hx), carries_join.mpr (Or.inr hy)⟩
    · exact ⟨g, List.mem_cons_of_mem _ hrest, hx, hy⟩

private theorem marked_choice {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) (hsep : ¬ joined x y l) :
    ∃ p ∈ rootPairs l.length, ∀ e ∈ rootPairs l.length, joined x y (coalesce l e) ↔ e = p := by
  obtain ⟨i, hi⟩ := owner hx
  obtain ⟨j, hj⟩ := owner hy
  have hne := hsep ∘ (joined_indices hi hj).mpr
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt⟩, fun _ he ↦
      coalesce_marked_iff hlt hi hj he⟩
  · refine ⟨(j, i), mem_filter.mpr ⟨mem_univ _, hlt⟩, fun e he ↦ ?_⟩
    change (∃ g ∈ coalesce l e, carries x g ∧ carries y g) ↔ _
    rw [← coalesce_marked_iff hlt hj hi he]
    exact exists_congr fun g ↦ and_congr_right fun _ ↦ and_comm

private theorem incoming_count {n : ℕ} {x y : Fin n} (l : List (GeneTree n))
    (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) [Decidable (joined x y l)] :
    (l.map (fun g ↦ flag x y g.2)).sum = if joined x y l then 0 else 2 := by
  classical
  obtain ⟨i, hi⟩ := owner hx
  obtain ⟨j, hj⟩ := owner hy
  have hflag (v : Fin l.length) : flag x y (l.get v).2 = if v = i ↔ v = j then 0 else 1 := by
    change (if carries x (l.get v) ↔ carries y (l.get v) then (0 : ℝ) else 1) = _
    simp only [hi, hj]
  rw [sum_by_index, if_congr (joined_indices hi hj) rfl rfl]
  simp_rw [hflag]
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h]
    have hterm (v : Fin l.length) : (if v = i ↔ v = j then (0 : ℝ) else 1) =
        (if v = i then 1 else 0) + (if v = j then 1 else 0) := by
      by_cases hi' : v = i <;> by_cases hj' : v = j <;> simp_all
    simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num

private theorem advance_joined {n : ℕ} {x y : Fin n} {l : List (GeneTree n)} (u : ℝ) :
    joined x y (l.map (GeneTree.elongate u)) ↔ joined x y l := by
  constructor
  · rintro ⟨g, hg, h₁, h₂⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    exact ⟨v, hv, h₁, h₂⟩
  · rintro ⟨g, hg, h₁, h₂⟩
    exact ⟨_, List.mem_map_of_mem hg, h₁, h₂⟩

private theorem advance_owners {n : ℕ} (x : Fin n) (l : List (GeneTree n)) (u : ℝ) :
    ownerCount x (l.map (GeneTree.elongate u)) = ownerCount x l := by
  delta ownerCount
  rw [List.map_map]
  rfl

private theorem advancing {n : ℕ} (x y : Fin n) (l : List (GeneTree n)) (u : ℝ) :
    pathLength x y (l.map (GeneTree.elongate u)) =
      pathLength x y l + u * (l.map (fun g ↦ flag x y g.2)).sum := by
  delta pathLength
  rw [List.map_map]
  have hmore : tipLength x y ∘ GeneTree.elongate u = fun g : GeneTree n ↦
      tipLength x y g + u * flag x y g.2 := by
    funext g
    delta tipLength GeneTree.elongate
    simp only [Function.comp_apply]
    ring
  rw [hmore, List.sum_map_add, List.sum_map_mul_left]

private def signal {n : ℕ} (x y : Fin n) (l : List (GeneTree n)) : ℝ :=
  exp (-4 / 3 * pathLength x y l)

private theorem advance_signal {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) (s μ : ℝ) [Decidable (joined x y l)] :
    signal x y (l.map (GeneTree.elongate (μ * s))) =
      signal x y l * (if joined x y l then 1 else exp (-(8 * μ / 3) * s)) := by
  delta signal
  rw [advancing, incoming_count l hx hy, mul_add, exp_add]
  split_ifs <;> simp
  ring

open scoped Classical in
/-- **Terminal marked-pair observation.** For a forest with accumulated path length $D$,
the discounted signal is $e^{-4D/3}$ if the pair has joined and $q e^{-4D/3}$ otherwise.
The constant $q$ is the signal in the ancestral continuation above this population.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3, conditional two-lineage signal. -/
def boundarySignal {n : ℕ} (x y : Fin n) (q : ℝ) (l : List (GeneTree n)) : ℝ :=
  signal x y l * (if joined x y l then 1 else q)

private theorem joined_of_small {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (hsmall : l.length ≤ 1) (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) : joined x y l := by
  obtain ⟨i, hi⟩ := owner hx
  obtain ⟨j, hj⟩ := owner hy
  exact (joined_indices hi hj).mpr (Fin.ext (by omega))

private theorem pair_average {n : ℕ} {x y : Fin n} {l : List (GeneTree n)} (hk : 2 ≤ l.length)
    (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) (q : ℝ) [Decidable (joined x y l)] :
    (∑ e ∈ rootPairs l.length, boundarySignal x y q (coalesce l e)) / (rootPairs l.length).card =
      signal x y l * (if joined x y l then 1 else
        (1 + ((l.length.choose 2 : ℝ) - 1) * q) / (l.length.choose 2 : ℝ)) := by
  classical
  have hs (e : Fin l.length × Fin l.length) (he : e ∈ rootPairs l.length) :
      signal x y (coalesce l e) = signal x y l := congrArg (fun t ↦ exp (-4 / 3 * t))
        (coalesce_pathLength x y l e he)
  by_cases h : joined x y l
  · rw [ite_eq_left h, mul_one]
    apply uniform_pair_average hk
    intro e he
    delta boundarySignal
    rw [hs e he, ite_eq_left (preserve_joined h he), mul_one]
  · obtain ⟨p, hp, hpair⟩ := marked_choice hx hy h
    rw [ite_eq_right h, sum_congr rfl (g := fun e ↦ signal x y l * (if e = p then 1 else q))
      (fun e he ↦ by delta boundarySignal; rw [hs e he, if_congr (hpair e he) rfl rfl]),
      ← mul_sum, marked_sum hp, pair_count, mul_div_assoc]

private theorem at_boundary {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (hx : ownerCount x l = 1) (hy : ownerCount y l = 1) (μ s q : ℝ) [Decidable (joined x y l)] :
    boundarySignal x y q (l.map (GeneTree.elongate (μ * s))) = signal x y l *
      (if joined x y l then 1 else exp (-(8 * μ / 3) * s) * q) := by
  classical
  delta boundarySignal
  rw [advance_signal hx hy, if_congr (advance_joined ..) rfl rfl]
  split_ifs <;> ring

private def horizonQ (a q : ℝ) : Option ℝ → ℝ
  | none => 1 / (1 + a)
  | some t => branchSignal a t q

private def validHorizon : Option ℝ → Prop
  | none => True
  | some t => 0 ≤ t

private theorem integrate_forest {n : ℕ} (x y : Fin n) (μ q : ℝ) (hμ : 0 ≤ μ)
    (F : List (GeneTree n) → ℝ) (fuel : ℕ) (H : Option ℝ) (hH : validHorizon H)
    (l : List (GeneTree n)) (hx : ownerCount x l = 1) (hy : ownerCount y l = 1)
    (hbudget : l.length ≤ fuel + 1) (hF : ∀ v, ownerCount x v = 1 → ownerCount y v = 1 →
      (v.length ≤ l.length) → (H = none → v.length = 1) → F v = boundarySignal x y q v) :
    withinPopulation μ F fuel H l = boundarySignal x y (horizonQ (8 * μ / 3) q H) l := by
  classical
  have hlen {v : List (GeneTree n)} (h : ownerCount x v = 1) : 0 < v.length := by
    obtain ⟨i, _⟩ := owner h
    exact Nat.zero_lt_of_lt i.isLt
  induction fuel generalizing H l with
  | zero =>
    have hj := joined_of_small hbudget hx hy
    change F l = _
    rw [hF l hx hy le_rfl (fun _ ↦ by have hpos := hlen hx; omega)]
    simp only [boundarySignal, ite_eq_left hj]
  | succ fuel ih =>
    rw [within_succ]
    split_ifs with hsmall
    · have hj := joined_of_small hsmall hx hy
      cases H with
      | none =>
        rw [hF l hx hy le_rfl (fun _ ↦ by have hpos := hlen hx; omega)]
        simp only [boundarySignal, ite_eq_left hj]
      | some t =>
        rw [hF _ ((advance_owners ..).trans hx) ((advance_owners ..).trans hy) (by simp) (by simp),
          at_boundary hx hy]
        simp only [boundarySignal, ite_eq_left hj]
    · have hsize : 2 ≤ l.length := by omega
      have hC : (0 : ℝ) < l.length.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hsize)
      have hprob : IsProbabilityMeasure (expMeasure (l.length.choose 2 : ℝ)) :=
        isProbabilityMeasure_expMeasure hC
      have hstep (s : ℝ) (H' : Option ℝ) (hH' : validHorizon H') (hroot : H = none → H' = none) :
          (∑ e ∈ rootPairs (l.map (GeneTree.elongate (μ * s))).length,
            withinPopulation μ F fuel H' (coalesce (l.map (GeneTree.elongate (μ * s))) e)) /
            (rootPairs (l.map (GeneTree.elongate (μ * s))).length).card = signal x y l *
              (if joined x y l then 1 else exp (-(8 * μ / 3) * s) *
                ((1 + ((l.length.choose 2 : ℝ) - 1) * horizonQ (8 * μ / 3) q H') /
                  (l.length.choose 2 : ℝ))) := by
        have hax := (advance_owners x l (μ * s)).trans hx
        have hay := (advance_owners y l (μ * s)).trans hy
        rw [sum_congr rfl (g := fun e ↦ boundarySignal x y (horizonQ (8 * μ / 3) q H')
          (coalesce (l.map (GeneTree.elongate (μ * s))) e)) (fun e he ↦ ih H' hH' _
            (owners_after_join hax he) (owners_after_join hay he)
            (by have hn := coalesce_length _ e he; rw [List.length_map] at hn; omega)
            (fun v hva hvb hle hs ↦ hF v hva hvb (by
              have hn := coalesce_length _ e he; rw [List.length_map] at hn; omega)
              (fun hh ↦ hs (hroot hh)))),
          pair_average (by simpa using hsize) hax hay, List.length_map, advance_signal hx hy,
          if_congr (advance_joined ..) rfl rfl]
        split_ifs <;> ring
      have ha : 0 ≤ 8 * μ / 3 := by positivity
      by_cases hj : joined x y l
      · have hconst : ∫ _s : ℝ, signal x y l ∂expMeasure (l.length.choose 2 : ℝ) =
            boundarySignal x y (horizonQ (8 * μ / 3) q H) l := by simp [boundarySignal, hj]
        rw [← hconst]
        apply integral_congr_ae
        refine ae_of_all _ fun s ↦ ?_
        cases H with
        | none => simpa only [ite_eq_left hj, mul_one] using hstep s none trivial (by simp)
        | some t =>
          dsimp only
          split_ifs with hts
          · rw [hF _ ((advance_owners ..).trans hx) ((advance_owners ..).trans hy)
                (by simp) (by simp),
              at_boundary hx hy, ite_eq_left hj, mul_one]
          · simpa only [ite_eq_left hj, mul_one] using hstep s (some (t - s))
              (sub_nonneg.mpr (le_of_not_ge hts)) (by simp)
      · obtain ⟨p, hp, _⟩ := marked_choice hx hy hj
        cases H with
        | none =>
          have hc := root_first_event hp ha
          simp only [marked_sum hp, pair_count, mul_div_assoc] at hc
          rw [← mul_div_assoc (8 : ℝ) μ 3] at hc
          change _ = signal x y l * (if joined x y l then 1 else 1 / (1 + 8 * μ / 3))
          rw [ite_eq_right hj, ← hc, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun s ↦ by
            simpa only [ite_eq_right hj, horizonQ] using hstep s none trivial (by simp))
        | some t =>
          have hc := finite_first_event hp ha (show 0 ≤ t from hH) q
          simp only [marked_sum hp, pair_count, mul_div_assoc] at hc
          rw [← mul_div_assoc (8 : ℝ) μ 3] at hc
          change _ = signal x y l * (if joined x y l then 1 else branchSignal (8 * μ / 3) t q)
          rw [ite_eq_right hj, ← hc, ← integral_const_mul]
          apply integral_congr_ae
          refine ae_of_all _ fun s ↦ ?_
          dsimp only
          split_ifs with hts
          · rw [hF _ ((advance_owners ..).trans hx) ((advance_owners ..).trans hy)
                (by simp) (by simp),
              at_boundary hx hy, ite_eq_right hj]
          · simpa only [ite_eq_right hj, horizonQ] using hstep s (some (t - s))
              (sub_nonneg.mpr (le_of_not_ge hts)) (by simp)

private theorem count_of_owner {n : ℕ} {x : Fin n} {l : List (GeneTree n)} {i : Fin l.length}
    (h : ∀ v, carries x (l.get v) ↔ v = i) : ownerCount x l = 1 := by
  classical
  delta ownerCount
  rw [sum_by_index]
  simp only [h, sum_ite_eq', mem_univ, ite_true]

/-- **Finite-branch projection for the recursive forest sampler.** Suppose one root carries
$x$ and one carries $y$, possibly the same root. A population of duration $t\ge0$ with
rate $\mu\ge0$ sends the boundary observation with continuation $q$ to the same observation
with continuation $Q(8\mu/3,t,q)$. The factor due to the path already present is retained
on both sides. The recursion needs at least the number of roots minus one steps.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; marked-pair projection through all mergers on a single finite branch. -/
theorem withinPopulation_finite {n : ℕ} (x y : Fin n) (l : List (GeneTree n))
    (i j : Fin l.length) (hx : ∀ v, carries x (l.get v) ↔ v = i)
    (hy : ∀ v, carries y (l.get v) ↔ v = j) {fuel : ℕ} (hk : l.length ≤ fuel + 1)
    {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (q : ℝ) :
    withinPopulation μ (boundarySignal x y q) fuel (some t) l =
      boundarySignal x y (branchSignal (8 * μ / 3) t q) l :=
  integrate_forest x y μ q hμ _ fuel (some t) ht l (count_of_owner hx) (count_of_owner hy) hk
    (fun _ _ _ _ _ ↦ rfl)

/-- **Root projection for the recursive forest sampler.** In the infinite population, a
forest with unique carriers for $x,y$ reaches their common ancestor. The expected final
path signal is the accumulated signal if the carriers coincide, and the accumulated signal
times $1/(1+8\mu/3)$ otherwise. The final payoff is the signal of the single completed
gene tree, with the sampler's zero fallback on a nonsingleton forest.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
§2 and Theorem 3; marked-pair projection through all mergers above the root. -/
theorem withinPopulation_root {n : ℕ} (x y : Fin n) (l : List (GeneTree n))
    (i j : Fin l.length) (hx : ∀ v, carries x (l.get v) ↔ v = i)
    (hy : ∀ v, carries y (l.get v) ↔ v = j) {fuel : ℕ} (hk : l.length ≤ fuel + 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    withinPopulation μ (fun fs ↦ match fs with
      | [g] => exp (-4 / 3 * pathLength x y [g]) | _ => 0) fuel none l =
      boundarySignal x y (1 / (1 + 8 * μ / 3)) l := by
  apply integrate_forest x y μ 1 hμ _ fuel none trivial l (count_of_owner hx) (count_of_owner hy) hk
  intro v _ _ _ hs
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp (hs rfl)
  simp only [boundarySignal, ite_self, mul_one, signal]

private theorem no_owner {n : ℕ} {x : Fin n} {l : List (GeneTree n)} (h : ownerCount x l = 0) :
    ∀ g ∈ l, ¬ carries x g := by
  classical
  delta ownerCount at h
  rw [sum_by_index, sum_boole, Nat.cast_id, card_eq_zero] at h
  intro g hg hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
  have hi : i ∈ univ.filter (fun v ↦ carries x (l.get v)) := mem_filter.mpr ⟨mem_univ i, hc⟩
  exact notMem_empty i (h ▸ hi)

private theorem merge_count {n : ℕ} {x : Fin n} {l : List (GeneTree n)}
    (hx : ownerCount x l ≤ 1) {e : Fin l.length × Fin l.length} (he : e ∈ rootPairs l.length) :
    ownerCount x (coalesce l e) = ownerCount x l := by
  classical
  by_cases hn : ownerCount x l = 0
  · apply coalesce_sum _ _ he
    simp only [carries_join, no_owner hn _ (List.get_mem l _), or_self, ite_false, add_zero]
  · have hone : ownerCount x l = 1 := by omega
    exact (owners_after_join hone he).trans hone.symm

private theorem absent_count {n : ℕ} (x y : Fin n) (l : List (GeneTree n))
    (h : ownerCount x l = 0 ∨ ownerCount y l = 0) :
    (l.map (fun g ↦ flag x y g.2)).sum = (ownerCount x l : ℝ) + ownerCount y l := by
  classical
  have hcast (v : Fin n) : (ownerCount v l : ℝ) =
      (l.map (fun g ↦ if carries v g then (1 : ℝ) else 0)).sum := by
    delta ownerCount
    simp only [sum_by_index, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcast, hcast, ← List.sum_map_add]
  apply congrArg List.sum
  refine List.map_congr_left fun g hg ↦ ?_
  change (if carries x g ↔ carries y g then (0 : ℝ) else 1) = _
  rcases h with h | h
  · by_cases hy : carries y g <;> simp [no_owner h g hg, hy]
  · by_cases hx : carries x g <;> simp [no_owner h g hg, hx]

private theorem absent_advance {n : ℕ} (x y : Fin n) (l : List (GeneTree n))
    (h : ownerCount x l = 0 ∨ ownerCount y l = 0) (u : ℝ) :
    signal x y (l.map (GeneTree.elongate u)) = signal x y l *
      exp (-4 / 3 * u * ((ownerCount x l : ℝ) + ownerCount y l)) := by
  delta signal
  rw [advancing, absent_count x y l h, mul_add, exp_add, mul_assoc (-4 / 3) u]

private theorem absent_not_joined {n : ℕ} {x y : Fin n} {l : List (GeneTree n)}
    (h : ownerCount x l = 0 ∨ ownerCount y l = 0) : ¬ joined x y l := by
  rintro ⟨g, hg, hx, hy⟩
  exact h.elim (fun h₁ ↦ no_owner h₁ g hg hx) (fun h₂ ↦ no_owner h₂ g hg hy)

private theorem absent_population {n : ℕ} (x y : Fin n) (μ c : ℝ) {u v : ℕ}
    (hu : u ≤ 1) (hv : v ≤ 1) (hz : u = 0 ∨ v = 0) (F : List (GeneTree n) → ℝ) (fuel : ℕ)
    (t : ℝ) (l : List (GeneTree n)) (hl : 0 < l.length) (hk : l.length ≤ fuel)
    (hx : ownerCount x l = u) (hy : ownerCount y l = v)
    (hF : ∀ s, ownerCount x s = u → ownerCount y s = v → 0 < s.length → s.length ≤ l.length →
      F s = c * signal x y s) :
    withinPopulation μ F fuel (some t) l = c * signal x y l * exp (-4 / 3 * (μ * t) * (u + v)) := by
  classical
  induction fuel generalizing t l with
  | zero => omega
  | succ fuel ih =>
    have ha (s : ℝ) := absent_advance x y l (hz.imp (hx.trans ·) (hy.trans ·)) (μ * s)
    simp only [hx, hy] at ha
    have hbound : F (l.map (GeneTree.elongate (μ * t))) = _ := hF _
      ((advance_owners ..).trans hx) ((advance_owners ..).trans hy) (by simpa using hl) (by simp)
    rw [within_succ]
    split_ifs with hsmall
    · rw [hbound, ha, mul_assoc c]
    · have hsize : 2 ≤ l.length := by omega
      have hprob : IsProbabilityMeasure (expMeasure (l.length.choose 2 : ℝ)) :=
        isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr (Nat.choose_pos hsize))
      trans ∫ _s : ℝ, c * signal x y l * exp (-4 / 3 * (μ * t) * (u + v))
        ∂expMeasure (l.length.choose 2 : ℝ)
      swap
      · simp
      apply integral_congr_ae
      refine ae_of_all _ fun s ↦ ?_
      dsimp only
      split_ifs
      · rw [hbound, ha, mul_assoc c]
      · apply uniform_pair_average (by simpa using hsize)
        intro e he
        have hshrink := coalesce_length _ e he
        rw [List.length_map] at hshrink
        have hax := (advance_owners x l (μ * s)).trans hx
        have hay := (advance_owners y l (μ * s)).trans hy
        rw [ih (t - s) _ (by omega) (by omega) ((merge_count (hax.le.trans hu) he).trans hax)
          ((merge_count (hay.le.trans hv) he).trans hay)
          (fun l' h₁ h₂ h₃ h₄ ↦ hF _ h₁ h₂ h₃ (by omega))]
        have hco := congrArg (fun z ↦ exp (-4 / 3 * z)) (coalesce_pathLength x y _ e he)
        change signal x y (coalesce _ e) = signal x y _ at hco
        have hadd : exp (-4 / 3 * (μ * t) * ((u : ℝ) + v)) =
            exp (-4 / 3 * (μ * s) * ((u : ℝ) + v)) * exp (-4 / 3 * (μ * (t - s)) * (u + v)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [hco, ha, hadd]
        ring

private theorem within_mul (n : ℕ) (μ c : ℝ) (F : List (GeneTree n) → ℝ) (fuel : ℕ)
    (H : Option ℝ) (l : List (GeneTree n)) :
    withinPopulation μ (fun v ↦ c * F v) fuel H l = c * withinPopulation μ F fuel H l := by
  induction fuel generalizing H l with
  | zero => rfl
  | succ fuel ih =>
    rw [within_succ, within_succ]
    split_ifs
    · rfl
    · rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun t ↦ ?_
      cases H with
      | none => simp only [ih, ← mul_sum, mul_div_assoc]
      | some u =>
        dsimp only
        split_ifs
        · rfl
        · simp only [ih, ← mul_sum, mul_div_assoc]

private theorem within_ext {n : ℕ} (x y : Fin n) (μ : ℝ) (F G : List (GeneTree n) → ℝ)
    (fuel : ℕ) (H : Option ℝ) (l : List (GeneTree n)) (hl : 0 < l.length)
    (hx : ownerCount x l ≤ 1) (hy : ownerCount y l ≤ 1) (hFG : ∀ s : List (GeneTree n),
      ownerCount x s = ownerCount x l → ownerCount y s = ownerCount y l → 0 < s.length →
      s.length ≤ l.length → F s = G s) :
    withinPopulation μ F fuel H l = withinPopulation μ G fuel H l := by
  induction fuel generalizing H l with
  | zero => exact hFG _ rfl rfl hl le_rfl
  | succ fuel ih =>
    have hmap (t : ℝ) := hFG (l.map (GeneTree.elongate (μ * t))) (advance_owners ..)
      (advance_owners ..) (by simpa using hl) (by simp)
    rw [within_succ, within_succ]
    split_ifs with hsmall
    · cases H with
      | none => exact hFG _ rfl rfl hl le_rfl
      | some t => exact hmap t
    · apply integral_congr_ae
      refine ae_of_all _ fun s ↦ ?_
      have hcont (H' : Option ℝ) (e : Fin (l.map (GeneTree.elongate (μ * s))).length ×
          Fin (l.map (GeneTree.elongate (μ * s))).length)
          (he : e ∈ rootPairs (l.map (GeneTree.elongate (μ * s))).length) := by
        have h₁ := (merge_count ((advance_owners x l (μ * s)).le.trans hx) he).trans
          (advance_owners x l (μ * s))
        have h₂ := (merge_count ((advance_owners y l (μ * s)).le.trans hy) he).trans
          (advance_owners y l (μ * s))
        have hn := coalesce_length _ e he
        rw [List.length_map] at hn
        exact ih H' _ (by omega) (h₁.le.trans hx) (h₂.le.trans hy) (fun v vx vy hv hb ↦
          hFG v (vx.trans h₁) (vy.trans h₂) hv (by omega))
      cases H with
      | none => exact congrArg (· / _) (sum_congr rfl (hcont none))
      | some t =>
        dsimp only
        split_ifs
        · exact hmap t
        · exact congrArg (· / _) (sum_congr rfl (hcont (some (t - s))))

end Domains.Biology.Phylogenetics.ForestPairSignal
