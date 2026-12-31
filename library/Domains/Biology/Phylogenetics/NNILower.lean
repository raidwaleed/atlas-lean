/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NNIConstruction
public import Domains.Biology.Phylogenetics.NNIStrings

/-!
# Crossings of the two arrangements

Every nonempty prefix of a string together with its arc leaves gives a cluster.
Between distinct arms the crossing test is just incidence. On each arm the full
opposite cluster crosses every prefix, so none of the designated clusters is common.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

open MetaMathlibExt.Complexity.NPComplete.TreeDistance.Internal

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount PlaneTree

variable {N B m : ℕ} {E : List (ℕ × ℕ)} {d : Bool} {i j u v : ℕ}

private theorem sets_spine (m : ℕ) (t : Shape) (l : List Shape) :
    sets m t ⊆ sets m (spine t l) ∧ ∀ y ∈ l, sets m y ⊆ sets m (spine t l) := by
  induction l generalizing t with
  | nil => exact ⟨Finset.Subset.refl _, by simp⟩
  | cons x l ih =>
    rw [spine_cons]
    obtain ⟨h, h'⟩ := ih (node t x)
    rw [sets_node] at h
    refine ⟨Finset.subset_union_left.trans ((Finset.subset_insert _ _).trans h), ?_⟩
    rintro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Finset.subset_union_right.trans ((Finset.subset_insert _ _).trans h)
    · exact h' _ hy

private def initial (E : List (ℕ × ℕ)) (B : ℕ) (d : Bool) (i j : ℕ) :=
  ports E d i ++ (strand E.length B d i).take (j+1)

private def mark (m : ℕ) (E : List (ℕ × ℕ)) (B : ℕ) (d : Bool) (p : ℕ × ℕ) :=
  tips m (comb (initial E B d p.1 p.2))

private def Valid (m N B : ℕ) (E : List (ℕ × ℕ)) := Input N E ∧ m = rootIndex N E.length B

private theorem init_block (E : List (ℕ × ℕ)) (N B : ℕ) (d : Bool) (hi : i < N) (j : ℕ) :
    ∃ l, initial E B d i j ++ l ∈ blocks N B E d := by
  refine ⟨(strand E.length B d i).drop (j+1), ?_⟩
  simp only [initial, List.append_assoc, List.take_append_drop]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem init_ne (g : Input N E) (hi : i < N) (B j : ℕ) (d : Bool) :
    initial E B d i j ≠ [] := fun h => g.ne _ hi (List.append_eq_nil_iff.mp h).1

private theorem mark_mem (g : Input N E) (hi : i < N) (m B j : ℕ) (d : Bool) :
    mark m E B d (i,j) ∈ sets m (display (blocks N B E d)) := by
  obtain ⟨l, hl⟩ := init_block E N B d hi j
  apply (sets_spine m (leaf 0) ((blocks N B E d).map comb)).2 _ (List.mem_map_of_mem hl)
  rw [comb_append (init_ne g hi B j d)]
  exact (sets_spine _ _ _).1 (tips_mem _ _)

private theorem init_lt (g : Valid m N B E) (hi : i < N) {x : ℕ}
    (hx : x ∈ initial E B d i j) : x < m := by
  obtain ⟨l, hl⟩ := init_block E N B d hi j
  rw [g.2]
  exact List.mem_range.mp ((g.1.layout B d).perm.mem_iff.mp (List.mem_cons_of_mem _
    (List.mem_flatten.mpr ⟨_, hl, List.mem_append_left _ hx⟩)))

private theorem init_nd (g : Input N E) (hi : i < N) (B j : ℕ) (d : Bool) :
    (initial E B d i j).Nodup := by
  obtain ⟨l, hl⟩ := init_block E N B d hi j
  have hn := (List.nodup_cons.mp ((g.layout B d).perm.nodup_iff.mpr List.nodup_range)).2
  obtain ⟨a, b, he⟩ := List.append_of_mem hl
  rw [he, List.flatten_append, List.flatten_cons] at hn
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1).1

private theorem mark_spec (g : Valid m N B E) (hi : i < N) (j : ℕ) (d : Bool)
    (x : Fin (m + 1)) : x ∈ mark m E B d (i,j) ↔ x.val ∈ initial E B d i j := by
  have hc : ∀ l : List ℕ, l ≠ [] → (comb l).leaves = (↑l : Multiset ℕ) := by
    rintro (_ | ⟨a,l⟩) h
    · contradiction
    · rw [comb, Layout.spine_leaves, leaves]; simp
  change x ∈ tips m (comb (initial E B d i j)) ↔ _
  rw [tips, leafSet, Multiset.mem_toFinset, draw, leaves_relabel, hc _ (init_ne g.1 hi B j d),
    Multiset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [lab_val (init_lt g hi hy)]
  · exact fun hy => ⟨_, hy, Fin.ext (lab_val (init_lt g hi hy))⟩

private theorem mark_sub (g : Valid m N B E) (hi : i < N) (hu : u < N) {e : Bool} :
    mark m E B d (i,j) ⊆ mark m E B e (u,v) → initial E B d i j ⊆ initial E B e u v := by
  intro h x hx
  have hval := lab_val (init_lt g hi hx)
  have hx' := (mark_spec g hu v e (lab m x)).mp (h ((mark_spec g hi j d _).mpr (hval.symm ▸ hx)))
  rwa [hval] at hx'

private theorem start (M B i j : ℕ) (d : Bool) (hb : 0 < B) :
    ∃ x, x ∈ (strand M B d i).take (j + 1) := by
  apply List.exists_mem_of_ne_nil
  intro he
  have hh := congrArg List.length he
  rw [List.length_take, len_strand, List.length_nil] at hh
  omega

private theorem arm_eq {e : Bool} (hb : 0 < B)
    (h : initial E B d i j ⊆ initial E B e u v) : i = u := by
  obtain ⟨x, hx⟩ := start E.length B i j d hb
  have hs := List.mem_of_mem_take hx
  rcases List.mem_append.mp (h (List.mem_append_right _ hx)) with h' | h'
  · exact (not_lt_of_ge (port_le h') (strand_gt hs)).elim
  · exact strand_unique hs (List.mem_of_mem_take h')

private theorem mark_inj (g : Valid m N B E) :
    Set.InjOn (mark m E B d) (↑(Finset.range N ×ˢ Finset.range B) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv he
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hij huv
  have h1 := mark_sub g hij.1 huv.1 he.le
  have h2 := mark_sub g huv.1 hij.1 he.ge
  obtain rfl := arm_eq (by omega) h1
  have hp := (List.perm_ext_iff_of_nodup (init_nd g.1 hij.1 B j d)
    (init_nd g.1 hij.1 B v d)).mpr (fun _ => ⟨fun hx => h1 hx, fun hx => h2 hx⟩)
  have hl := hp.length_eq
  simp only [initial, List.length_append, List.length_take, len_strand] at hl
  exact Prod.ext rfl (by dsimp; omega)

private theorem self_cross (g : Valid m N B E) (hi : i < N) (hb : 0 < B) (d : Bool) (j : ℕ) :
    ¬ Laminar2 (mark m E B d (i,j)) (mark m E B (!d) (i,B-1)) := by
  have bad : ∀ e : Bool, ∀ a b : ℕ, ¬ initial E B e i a ⊆ initial E B (!e) i b := by
    intro e a b h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (g.1.ne e hi)
    rcases List.mem_append.mp (h (List.mem_append_left _ hx)) with h' | h'
    · have he : (i,i) ∈ E := by
        cases e
        · exact port_edge.mp ⟨x, hx, h'⟩
        · exact port_edge.mp ⟨x, h', hx⟩
      exact (g.1.valid _ he).2.2 rfl
    · exact not_lt_of_ge (port_le hx) (strand_gt (List.mem_of_mem_take h'))
  rintro (h | h | h)
  · exact bad d _ _ (mark_sub g hi hi h)
  · apply bad (!d) (B-1) j
    rw [Bool.not_not]; exact mark_sub g hi hi h
  obtain ⟨x, hx⟩ := start E.length B i j d hb
  have hm : x ∈ initial E B d i j := List.mem_append_right _ hx
  have ht : x ∈ initial E B (!d) i (B-1) := by
    apply List.mem_append_right
    rw [Nat.sub_add_cancel hb, List.take_of_length_le (len_strand _ _ _ _).le]
    exact mem_strand.mpr (mem_strand.mp (List.mem_of_mem_take hx))
  have hv := lab_val (init_lt g hi hm)
  exact Finset.disjoint_left.mp h ((mark_spec g hi _ _ (lab m x)).mpr (hv.symm ▸ hm))
    ((mark_spec g hi _ _ _).mpr (hv.symm ▸ ht))

private theorem cross (g : Valid m N B E) (hi : i < N) (hu : u < N) (hb : 0 < B)
    (hne : i ≠ u) (j v : ℕ) :
    ¬ Laminar2 (mark m E B true (u,v)) (mark m E B false (i,j)) ↔ (i,u) ∈ E := by
  constructor
  · intro h
    have hd : ¬ Disjoint (mark m E B true (u,v)) (mark m E B false (i,j)) :=
      fun hh => h (Or.inr (Or.inr hh))
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hd
    have hy' := List.mem_append.mp ((mark_spec g hi j false x).mp hy)
    have hx' := List.mem_append.mp ((mark_spec g hu v true x).mp hx)
    rcases hy' with h1 | h1 <;> rcases hx' with h2 | h2
    · exact port_edge.mp ⟨_, h1, h2⟩
    · exact (not_lt_of_ge (port_le h1) (strand_gt (List.mem_of_mem_take h2))).elim
    · exact (not_lt_of_ge (port_le h2) (strand_gt (List.mem_of_mem_take h1))).elim
    · exact (hne (strand_unique (List.mem_of_mem_take h1) (List.mem_of_mem_take h2))).elim
  · rintro he (h | h | h)
    · exact hne (arm_eq hb (mark_sub g hu hi h)).symm
    · exact hne (arm_eq hb (mark_sub g hi hu h))
    obtain ⟨x, hx, hy⟩ := port_edge.mpr he
    have h1 : x ∈ initial E B false i j := List.mem_append_left _ hx
    have h2 : x ∈ initial E B true u v := List.mem_append_left _ hy
    have hv := lab_val (init_lt g hi h1)
    exact Finset.disjoint_left.mp h ((mark_spec g hu _ _ (lab m x)).mpr (hv.symm ▸ h2))
      ((mark_spec g hi _ _ _).mpr (hv.symm ▸ h1))

/- For positive string width, every path between the encoded trees gives an
independent set accounting for the diagonal savings, up to N squared other pairs. -/
theorem Input.lower {K : ℕ} {T U : UnrootedBinaryTree (Fin (m + 1))}
    (g : Input N E) (hm : m = rootIndex N E.length B) (hb : 0 < B)
    (hT : clusterSet T (Fin.last m) = sets m (display (blocks N B E false)))
    (hU : clusterSet U (Fin.last m) = sets m (display (blocks N B E true)))
    (h : NNIDistanceAtMost T U K) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i < N) ∧ (∀ e ∈ E, ¬ (e.1 ∈ I ∧ e.2 ∈ I)) ∧
      2 * (N * B) ≤ K + (I.card * B + N * N) := by
  have hg : Valid m N B E := ⟨g, hm⟩
  refine independent_of_strings (a := Fin.last m) h (fun e he => (g.valid _ he).2.2) g.sym
    (mark m E B false) (mark m E B true) _ rfl ?_ ?_ (mark_inj hg) (mark_inj hg) ?_
  · rintro ⟨i,j⟩ hij
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    refine Finset.mem_sdiff.mpr ⟨by rw [hT]; exact mark_mem g hi m B j false, fun he => ?_⟩
    exact self_cross hg hi hb false j (laminar_of_mem U _ he
      (hU ▸ mark_mem g hi m B (B-1) true))
  · rintro ⟨i,j⟩ hij
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    refine Finset.mem_sdiff.mpr ⟨by rw [hU]; exact mark_mem g hi m B j true, fun he => ?_⟩
    exact self_cross hg hi hb true j (laminar_of_mem T _ he
      (hT ▸ mark_mem g hi m B (B-1) false))
  · rintro ⟨i,j⟩ hi ⟨u,v⟩ hu hne
    exact cross hg (Finset.mem_range.mp (Finset.mem_product.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_product.mp hu).1) hb hne j v

end MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal
