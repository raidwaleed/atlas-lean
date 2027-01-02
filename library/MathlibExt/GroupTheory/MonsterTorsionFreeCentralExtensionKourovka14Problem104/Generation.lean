/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.LocalGeneration
public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Charts
public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Tower
public import MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104.Generators

/-!
# Extending a single local group

The image of the last slot under the encoding permutation contains the residual patch
and meets the slot. This intersection allows gluing there, then along all shifts, and
finally along four translates of the resulting patch.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PrefixPerm

local notation "Sym" => Equiv.Perm ℕ
local notation "R" => Set.range

variable {L : Subgroup Sym} {U W B J : Set ℕ} {a p d : Sym} {s : ℕ → ℕ ↪ ℕ}

private theorem Full.subset (h : Full L U) (sub : W ⊆ U) : Full L W :=
  fun _ _ hu hv ↦ h (hu.trans sub) (hv.trans sub)

private theorem widen (h : Full L U) (p : Patch U) (le : L ≤ groupV) (ha : a ∈ L)
    (over : (U ∩ a '' U).Nonempty) : Full L (U ∪ a '' U) ∧ Patch (U ∪ a '' U) :=
  ⟨h.glue (h.image ha (le ha)) p (p.image (le ha)) over, p.union (p.image (le ha))⟩

/-- Suppose `B` and `J` are patches, `J` meets its image under `a`, and `J` together
with the images of `B` under powers −2, −1, 0, and 1 of `a` covers the space. A subgroup
of the prefix group containing `a` and all cylinder exchanges on `B ∪ J` contains the
whole prefix group. -/
theorem cover_group (le : L ≤ groupV) (ha : a ∈ L) (pb : Patch B) (pj : Patch J)
    (over : ∃ x ∈ J, a x ∈ J)
    (cover : ∀ x, x ∈ J ∨ a (a x) ∈ B ∨ a x ∈ B ∨ x ∈ B ∨ a⁻¹ x ∈ B)
    (h : Full L (B ∪ J)) : groupV ≤ L := by
  obtain ⟨y, hy, hy'⟩ := over
  have back (U : Set ℕ) (hu : J ⊆ U) : (U ∩ ⇑a⁻¹ '' U).Nonempty :=
    ⟨y, hu hy, a y, hu hy', by simp⟩
  obtain ⟨h₁, p₁⟩ := widen h (pb.union pj) le ha ⟨a y, .inr hy', y, .inr hy, rfl⟩
  obtain ⟨h₂, p₂⟩ := widen h₁ p₁ le (L.inv_mem ha) (back _ fun _ h ↦ .inl (.inr h))
  have h₃ := (widen h₂ p₂ le (L.inv_mem ha)
    (back _ fun _ h ↦ .inl (.inl (.inr h)))).1
  apply Full.top
  apply h₃.subset
  intro x _
  rcases cover x with h | h | h | h | h
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inr ⟨a x, .inr ⟨a (a x), .inl (.inl h), by simp⟩, by simp⟩
  · exact .inl (.inr ⟨a x, .inl (.inl h), by simp⟩)
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inr ⟨a⁻¹ x, .inl h, by simp⟩))

private theorem glue_slots (pj : Patch J) (nj : J.Nonempty)
    (ps : ∀ i ≤ 1506, Patch (R (s i))) (hs : ∀ i ≤ 1506, Full L (R (s i) ∪ J))
    (cover : ∀ x ∈ B, ∃ i ≤ 1506, x ∈ R (s i)) : Full L (B ∪ J) := by
  have go (n : ℕ) (hn : n ≤ 1506) :
      ∃ U, Full L U ∧ Patch U ∧ J ⊆ U ∧ ∀ i ≤ n, R (s i) ⊆ U := by
    induction n with
    | zero =>
      exact ⟨_, hs 0 hn, (ps 0 hn).union pj, Set.subset_union_right, fun i hi ↦
        (show i = 0 by omega) ▸ Set.subset_union_left⟩
    | succ n ih =>
      obtain ⟨U, hu, pu, sub, old⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := nj
      have pk := (ps _ hn).union pj
      refine ⟨_, hu.glue (hs _ hn) pu pk ⟨y, sub hy, .inr hy⟩, pu.union pk,
        sub.trans Set.subset_union_left, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | lt
      · exact Set.subset_union_left.trans Set.subset_union_right
      · exact (old i (by omega)).trans Set.subset_union_left
  obtain ⟨U, hu, _, sub, all⟩ := go 1506 le_rfl
  apply hu.subset
  refine Set.union_subset ?_ sub
  intro x hx
  obtain ⟨i, hi, h⟩ := cover x hx
  exact all i hi h

/-- Let the images of embeddings 0 through 1506 be patches covering `B`. Suppose a
subgroup of the prefix group contains a permutation shifting slots 0 through 1505 forward
pointwise and fixing a nonempty patch `J`, all cylinder exchanges on slot 0, and an element
taking slot 1506 to a set containing `J` and meeting that slot. The subgroup contains all
cylinder exchanges on `B ∪ J`. -/
private theorem through_last (le : L ≤ groupV) (hp : p ∈ L) (hd : d ∈ L)
    (pj : Patch J) (nj : J.Nonempty)
    (ps : ∀ i ≤ 1506, Patch (R (s i))) (cover : ∀ x ∈ B, ∃ i ≤ 1506, x ∈ R (s i))
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (idle : ∀ x ∈ J, p x = x)
    (reach : J ⊆ d '' R (s 1506)) (meet : (R (s 1506) ∩ d '' R (s 1506)).Nonempty)
    (base : Full L (R (s 0))) : Full L (B ∪ J) := by
  have act (n : ℕ) (hn : n ≤ 1506) (x : ℕ) : (p ^ n) (s 0 x) = s n x := by
    simpa using shift_pow step 0 n (by omega) x
  have pow (n : ℕ) (hn : n ≤ 1506) : (p ^ n) '' R (s 0) = R (s n) := by
    rw [← Set.range_comp, show ⇑(p ^ n) ∘ ⇑(s 0) = s n from funext (act n hn)]
  have last := base.image (L.pow_mem hp 1506) (le (L.pow_mem hp 1506))
  rw [pow 1506 le_rfl] at last
  have extended := (widen last (ps 1506 le_rfl) le hd meet).1
  have hm := L.inv_mem (L.pow_mem hp 1506)
  have start : Full L (R (s 0) ∪ J) := by
    apply (extended.image hm (le hm)).subset
    rintro x (⟨y, rfl⟩ | hx)
    · exact ⟨(p ^ 1506) (s 0 y), .inl ⟨y, (act _ le_rfl y).symm⟩, by simp⟩
    · exact ⟨x, .inr (reach hx), Equiv.Perm.inv_eq_iff_eq.mpr
        (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (idle x hx) _).symm⟩
  apply glue_slots pj nj ps _ cover
  intro i hi
  have h := start.image (L.pow_mem hp i) (le (L.pow_mem hp i))
  rw [Set.image_union, pow i hi] at h
  apply h.subset
  exact Set.union_subset_union_right _ fun x hx ↦
    ⟨x, hx, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (idle x hx) i⟩

private theorem base_period (row : Row s 1506 U)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (wrap : ∀ x, p (s 1506 x) = s 0 x)
    {c : Sym} (act : ∀ x ∈ U, c x = p x) (x : ℕ) (hx : x ∈ U) : (c ^ 1507) x = x := by
  obtain ⟨i, hi, y, rfl⟩ := row.cover _ hx
  have go (j : ℕ) (hj : j ≤ 1506) : (c ^ j) (s 0 y) = s j y := by
    have st (k : ℕ) (hk : k < 1506) (z : ℕ) : c (s k z) = s (k + 1) z :=
      (act _ (row.sub _ hk.le (Set.mem_range_self z))).trans (step k hk z)
    simpa using shift_pow st 0 j (by omega) y
  have base : (c ^ 1507) (s 0 y) = s 0 y := by
    rw [show 1507 = 1506 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, go _ le_rfl,
      act _ (row.sub 1506 le_rfl (Set.mem_range_self y)), wrap]
  rw [← go i hi, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add,
    Equiv.Perm.mul_apply, base]

private theorem local_copy {q c r : Sym} {E : Set ℕ} {g : ℕ → Sym}
    (row : Row s 1506 B) (hp : p ∈ L)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (gen : Subgroup.closure (g '' Set.Iio 225) = groupV)
    (tour : Tour g (fun i ↦ s i) c q r E J)
    (hd : d ∈ L) (act : ∀ x ∈ B, d x = q x)
    {w : Sym} (hw : w ∈ L) (rot : ∀ x ∈ window (fun i ↦ s i) 1, w x = c x)
    (off : ∀ x ∉ window (fun i ↦ s i) 1, w x = x) :
    ∀ v ∈ groupV, Equiv.Perm.viaEmbeddingHom (s 0) v ∈ L := by
  have turn (x : ℕ) : w⁻¹ (s 1 x) = s 2 x := by
    rw [Equiv.Perm.inv_eq_iff_eq, rot _ ⟨2, by decide, by decide, x, rfl⟩]
    exact (tour.down 1 (by decide) (by decide) x).symm
  have ci (x : ℕ) (hx : x ∉ window (fun i ↦ s i) 1) : w⁻¹ x = x :=
    Equiv.Perm.inv_eq_iff_eq.mpr (off x hx).symm
  have middle (i : ℕ) (hi : i < 1506) (lo : 6 ≤ i) (x : ℕ) :
      d (s i x) = s i (payload g i x) :=
    (act _ (row.sub i hi.le (Set.mem_range_self _))).trans
      (tour.act i hi (by omega) (by omega) x)
  suffices groupV ≤ L.comap (Equiv.Perm.viaEmbeddingHom (s 0)) from fun _ hv ↦ this hv
  apply (Subgroup.closure_le _).mpr
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := swap_commutator hv
  rw [← gen] at hx hy
  exact local_commutator hp hd (L.inv_mem hw) row.dis step ci turn tour.invol middle hx hy

private theorem generate_from_row {q : Sym} {g : ℕ → Sym}
    (le : L ≤ groupV) (ha : a ∈ L) (t : Tower a U B J)
    (pu : Patch U) (row : Row s 1506 U) (start : ∃ w, ⇑(s 0) = put w)
    (step : ∀ i < 1506, ∀ x, p (s i x) = s (i + 1) x)
    (last : ∀ x, p (s 1506 x) = s 0 x) (idle : ∀ x ∉ U, p x = x)
    (gen : Subgroup.closure (g '' Set.Iio 225) = groupV)
    (inv : ∀ i, Function.Involutive (g i))
    (enc : Encoding (fun i ↦ (s i).trans a.toEmbedding) B J g q)
    (conj : p * q * a * (p * q)⁻¹ ∈ L) : groupV ≤ L := by
  let z := fun i ↦ (s i).trans a.toEmbedding
  have row' : Row z 1506 B := t.middle ▸ row.image (le ha)
  let b := a * p * a⁻¹
  let c := p * q * a * (p * q)⁻¹ * a⁻¹
  have hc : c ∈ L := L.mul_mem conj (L.inv_mem ha)
  have up (i : ℕ) (hi : i < 1506) (x : ℕ) : b (z i x) = z (i + 1) x := by
    change b (a (s i x)) = a (s (i + 1) x)
    simp [b, step i hi]
  have wrap (x : ℕ) : b (z 1506 x) = z 0 x := by
    change b (a (s 1506 x)) = a (s 0 x)
    simp [b, last]
  obtain ⟨tour, act, post⟩ := t.orbits row' idle up wrap (fun i _ ↦ inv i) enc
  have cover (x : ℕ) (hx : x ∉ U) :
      x ∈ (U ∪ B)ᶜ ∨ ∃ i ≤ 1506, x ∈ R (z i) := by
    by_cases h : x ∈ B
    · exact .inr (row'.cover x h)
    exact .inl fun e ↦ e.elim hx h
  obtain ⟨⟨n, en⟩, m, turn, off⟩ :=
    tour.extract U p cover idle act (base_period row step last act)
  have hp : p ∈ L := en ▸ L.pow_mem hc n
  have hb : b ∈ L := L.mul_mem (L.mul_mem ha hp) (L.inv_mem ha)
  have hd := L.mul_mem hc hb
  have copy := local_copy row' hb up gen tour hd post (L.pow_mem hc m) turn off
  obtain ⟨w, hw⟩ := start
  have base : Full L (R (s 0)) := by
    apply full_of_lift hw
    intro v hv
    have ht := copy v hv
    have eq (x : ℕ) : a (s 0 x) = z 0 x := rfl
    rw [← transport eq] at ht
    simpa [mul_assoc] using L.mul_mem (L.inv_mem ha) (L.mul_mem ht ha)
  have base' : Full L (R (z 0)) := by
    change Full L (R (a ∘ s 0))
    rw [Set.range_comp]
    exact base.image ha (le ha)
  have pb : Patch B := t.middle ▸ pu.image (le ha)
  obtain ⟨x, hx, hx'⟩ := t.overlap
  apply cover_group le ha pb t.patch ⟨x, hx, hx'⟩ t.cover
  refine through_last le hb hd t.patch ⟨x, hx⟩ (fun i hi ↦ (row'.table i hi).patch)
    row'.cover up (fun y hy ↦ t.conj_idle idle _ (Set.disjoint_left.mp t.jb hy)) ?_ ?_ base'
  · intro y hy
    have hq := enc.enter y hy
    exact ⟨q y, hq, (post _ (row'.sub _ le_rfl hq)).trans (enc.back _)⟩
  · obtain ⟨y, hy⟩ := enc.stay
    have h : z 1506 y ∈ R (z 1506) := Set.mem_range_self _
    exact ⟨_, h, _, h, (post _ (row'.sub _ le_rfl h)).trans hy⟩

/-- Every element of the prefix group with nonidentity square generates the group
together with one conjugate by an element of the group. -/
theorem generates (ha : a ∈ groupV) (hne : a * a ≠ 1) :
    ∃ h ∈ groupV, ∀ L : Subgroup Sym, L ≤ groupV → a ∈ L → h * a * h⁻¹ ∈ L → groupV ≤ L := by
  obtain ⟨u, J, t⟩ := tower ha hne
  obtain ⟨s, row, start⟩ := partition 1506 u
  obtain ⟨p, hp, step, last, idle⟩ := row.cycle
  obtain ⟨g, mem, inv, gen⟩ := generators
  obtain ⟨x, hx, _⟩ := t.overlap
  obtain ⟨q, hq, enc⟩ := (row.image ha).encode t.jb.symm t.patch ⟨x, hx⟩ g mem inv
  exact ⟨p * q, groupV.mul_mem hp hq, fun _ le h ↦
    generate_from_row le h t (patch_put u) row start step last idle gen inv enc⟩

end MathlibExt.GroupTheory.PrefixPerm
