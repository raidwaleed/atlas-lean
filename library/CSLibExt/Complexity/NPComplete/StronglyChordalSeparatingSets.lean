/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs

/-!
# Separating alternating walks in strongly chordal graphs

For a three-step walk `a, b, c, d` (loops allowed), look for a return route from `a` to `d`
of odd length. Its internal vertices must miss the closed neighbourhood of `b` at even
positions and that of `c` at odd positions. If `a` and `d` are not close, a shortest such
route produces an even cycle without odd chords, except that consecutive vertices might
coincide. Such a repetition instead produces an induced cycle of length at least four.
Taking `b = c` lets the same test detect failures of ordinary chordality.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b c d : V} {m n : ℕ}

private def Near (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

private lemma Near.symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm

private lemma Near.adj {x y : V} (h : Near G x y) (hne : x ≠ y) : G.Adj x y :=
  Or.resolve_left h hne

private def Next (n i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)

private lemma cycle_adj (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ Next n i.val j.val ∧ i ≠ j := by
  rw [cycleGraph_adj', Ne, Fin.ext_iff]
  unfold Next
  rcases le_total i j with h | h
  · rw [Fin.sub_val_of_le h]
    rcases h.eq_or_lt with rfl | h
    · rw [Fin.sub_val_of_le (le_refl _)]; omega
    rw [Fin.coe_sub_iff_lt.mpr h]; omega
  · rw [Fin.sub_val_of_le h]
    rcases h.eq_or_lt with rfl | h
    · rw [Fin.sub_val_of_le (le_refl _)]; omega
    rw [Fin.coe_sub_iff_lt.mpr h]; omega

-- A route records only the restrictions on internal vertices, so that a further step can
-- be certified locally. Consecutive vertices may be equal.
private def Route (G : SimpleGraph V) (a b c d : V) (m : ℕ) (f : ℕ → V) : Prop :=
  f 0 = a ∧ f m = d ∧ (∀ i, i < m → Near G (f i) (f (i + 1))) ∧
  ∀ i, 0 < i → i < m → ¬Near G (f i) (if i % 2 = 0 then b else c)

-- Without the parity requirement we use the same excluded neighbourhood on both sides.
private lemma shortest (h : ∃ m f, Route G a b c d m f ∧ (b ≠ c → m % 2 = 1)) :
    ∃ m f, Route G a b c d m f ∧ (b ≠ c → m % 2 = 1) ∧
      ∀ i j, i < j → j ≤ m → (b ≠ c → i % 2 ≠ j % 2) → Near G (f i) (f j) → j = i + 1 := by
  classical
  let m := Nat.find h
  obtain ⟨f, hr, hp⟩ := Nat.find_spec h
  refine ⟨m, f, hr, hp, ?_⟩
  obtain ⟨ha, hd, hs, ht⟩ := hr
  intro i j hij hj hpar he
  by_contra hgap
  let k := j - (i + 1)
  let g (l : ℕ) := if l ≤ i then f l else f (l + k)
  have hk (hne : b ≠ c) : k % 2 = 0 := by have := hpar hne; omega
  change f m = d at hd
  change ∀ l, l < m → _ at hs
  change ∀ l, 0 < l → l < m → _ at ht
  change b ≠ c → m % 2 = 1 at hp
  have hmin : m ≤ m - k := by
    apply Nat.find_min' h
    refine ⟨g, ⟨by simp [g, ha], by simp [g, show ¬m - k ≤ i by omega,
      show m - k + k = m by omega, hd], ?_, ?_⟩, fun hne => ?_⟩
    · intro l hl
      unfold g
      split_ifs with h₁ h₂
      · exact hs _ (by omega)
      · rw [show l = i by omega, show i + 1 + k = j by omega]; exact he
      · omega
      · rw [show l + 1 + k = l + k + 1 by omega]; exact hs _ (by omega)
    · intro l hl hl'
      unfold g
      split
      · exact ht _ hl (by omega)
      · have haux : (if l % 2 = 0 then b else c) =
            (if (l + k) % 2 = 0 then b else c) := by
          by_cases hbc : b = c
          · simp [hbc]
          · have := hk hbc; split_ifs <;> first | rfl | omega
        rw [haux]; exact ht _ (by omega) (by omega)
    · have := hk hne; have := hp hne; omega
  omega

private lemma chordal_route (hG : IsStronglyChordal G) (hab : Near G a b)
    (hdb : Near G d b) {f : ℕ → V} (hr : Route G a b b d m f) : Near G a d := by
  by_contra hne
  obtain ⟨k, g, ⟨ha, hd, hs, ht⟩, -, hmin⟩ := shortest ⟨m, f, hr, by simp⟩
  simp only [ite_self] at ht
  have hk : 2 ≤ k := by
    by_cases h : k = 0
    · subst k; exact (hne (.inl (ha.symm.trans hd))).elim
    by_contra! hl
    have := hs 0 (by omega)
    rw [ha, ← show k = 0 + 1 by omega, hd] at this
    exact hne this
  have step (i j : ℕ) (hij : i < j) (hj : j ≤ k) :
      Near G (g i) (g j) ↔ j = i + 1 := by
    exact ⟨hmin _ _ hij hj (by simp), fun e => e.symm ▸ hs i (by omega)⟩
  have inj (i j : ℕ) (hij : i < j) (hj : j ≤ k) : g i ≠ g j := by
    intro he
    have := (step i j hij hj).mp (.inl he)
    by_cases h : j < k
    · have hx := hs j h
      rw [← he] at hx
      have := (step i (j + 1) (by omega) h).mp hx
      omega
    · have hx := hs (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, he] at hx
      have := (step (i - 1) j (by omega) hj).mp hx
      omega
  have end_ne (i : ℕ) (hi : i ≤ k) : g i ≠ b := by
    intro he
    by_cases h : i = 0
    · subst i; exact hne (by rw [← ha, he]; exact hdb.symm)
    by_cases h' : i = k
    · subst i; exact hne (by rw [← hd, he]; exact hab)
    exact ht i (by omega) (by omega) (.inl he)
  let e (i : Fin (k + 2)) := if i.val ≤ k then g i.val else b
  have pair (i j : Fin (k + 2)) (h : i.val < j.val) :
      e i ≠ e j ∧ (Near G (e i) (e j) ↔ Next (k + 2) i.val j.val) := by
    simp only [e, ite_eq_left (show i.val ≤ k by omega), Next]
    split
    · exact ⟨inj _ _ h ‹_›, (step _ _ h ‹_›).trans (by omega)⟩
    · refine ⟨end_ne _ (by omega), ?_⟩
      by_cases h₀ : i.val = 0
      · rw [h₀, ha]; exact iff_of_true hab (by omega)
      by_cases h₁ : i.val = k
      · rw [h₁, hd]; exact iff_of_true hdb (by omega)
      exact iff_of_false (ht _ (by omega) (by omega)) (by omega)
  apply hG.1 (k + 2) (by omega)
  refine ⟨⟨⟨e, ?_⟩, ?_⟩⟩
  · intro i j he
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((pair i j h).1 he).elim
    · exact Fin.ext h
    · exact ((pair j i h).1 he.symm).elim
  · intro i j
    change G.Adj (e i) (e j) ↔ _
    wlog h : i.val ≤ j.val generalizing i j
    · rw [adj_comm, adj_comm (G := cycleGraph _)]; exact this (by omega)
    rcases h.eq_or_lt with h | h
    · rw [Fin.ext h]; simp
    obtain ⟨hneq, hnear⟩ := pair i j h
    rw [cycle_adj, and_iff_left (show i ≠ j by omega), ← hnear]
    exact ⟨Or.inr, fun h => h.adj hneq⟩

-- In an obstruction the closed-neighbourhood relation across the parity classes is exactly
-- the cycle relation. The two copies of a vertex could a priori occur on opposite sides.
private def Hole (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop :=
  ∀ i j, i < n → j < n → i % 2 ≠ j % 2 → (Near G (f i) (f j) ↔ Next n i j)

private lemma no_repeat (hG : IsStronglyChordal G) (hn : 6 ≤ n) (hp : n % 2 = 0)
    {f : ℕ → V} (h : Hole G n f) : f 0 ≠ f 1 := by
  intro he
  have ha := (h 2 1 (by omega) (by omega) (by decide)).mpr (by unfold Next; omega)
  rw [← he] at ha
  have hd := (h (n - 1) 0 (by omega) (by omega) (by omega)).mpr (by unfold Next; omega)
  have hne : ¬Near G (f 2) (f (n - 1)) := by
    rw [h _ _ (by omega) (by omega) (by omega)]; unfold Next; omega
  apply hne
  apply chordal_route (m := n - 3) (f := fun i => f (i + 2)) hG ha hd
  refine ⟨rfl, congrArg f (by omega), ?_, ?_⟩
  · intro i hi
    exact (h _ _ (by omega) (by omega) (by omega)).mpr (by unfold Next; omega)
  · intro i hi hi'
    rw [ite_self]
    by_cases p : (i + 2) % 2 = 0
    · rw [he, h _ _ (by omega) (by omega) (by omega)]; unfold Next; omega
    · rw [h _ _ (by omega) (by omega) p]; unfold Next; omega

private lemma hole_injective (hG : IsStronglyChordal G) (hn : 6 ≤ n) (hp : n % 2 = 0)
    {f : ℕ → V} (h : Hole G n f) (i j : ℕ) (hi : i < n) (hj : j < n)
    (he : f i = f j) : i = j := by
  have step (x y : ℕ) (hx : x < n) (hy : y < n) (hxy : f x = f y) :
      ¬(x + 1 = y ∨ x + 1 = n ∧ y = 0) := by
    intro hnext
    let r (z : ℕ) := if x + z < n then x + z else x + z - n
    have hrot : Hole G n (fun z => f (r z)) := by
      intro u v hu hv hp'
      have aux (z) (hz : z < n) : r z < n := by unfold r; split <;> omega
      have hpar : r u % 2 ≠ r v % 2 := by unfold r; split_ifs <;> omega
      rw [h _ _ (aux u hu) (aux v hv) hpar]
      unfold Next r
      split_ifs <;> omega
    apply no_repeat hG hn hp hrot
    have e₁ : r 1 = y := by unfold r; split <;> omega
    simpa only [show r 0 = x by simp [r, hx], e₁] using hxy
  by_cases hpar : i % 2 ≠ j % 2
  · have := (h i j hi hj hpar).mp (.inl he)
    have := step i j hi hj he
    have := step j i hj hi he.symm
    unfold Next at *
    omega
  have aux (l : ℕ) (hl : l < n) (hnx : Next n i l) : Next n j l := by
    have hq : i % 2 ≠ l % 2 := by unfold Next at hnx; omega
    have ha := (h i l hi hl hq).mpr hnx
    rw [he] at ha
    exact (h j l hj hl (by omega)).mp ha
  have left := aux (if i = 0 then n - 1 else i - 1) (by split <;> omega)
    (by unfold Next; split <;> omega)
  have right := aux (if i + 1 = n then 0 else i + 1) (by split <;> omega)
    (by unfold Next; split <;> omega)
  unfold Next at left right
  split at left <;> split at right <;> omega

private lemma no_hole (hG : IsStronglyChordal G) (hn : 6 ≤ n) (hp : n % 2 = 0)
    {f : ℕ → V} (h : Hole G n f) : False := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 3 := ⟨n - 3, by omega⟩
  let e : cycleGraph (l + 3) →g G := ⟨fun i => f i.val, by
    intro i j hij
    obtain ⟨hij, -⟩ := (cycle_adj i j).mp hij
    have hpar : i.val % 2 ≠ j.val % 2 := by unfold Next at hij; omega
    exact ((h _ _ i.isLt j.isLt hpar).mpr hij).adj
      (fun he => hpar (congrArg (· % 2) (hole_injective hG hn hp h _ _ i.isLt j.isLt he)))⟩
  have hinj : Function.Injective e := fun i j he => Fin.ext
    (hole_injective hG hn hp h _ _ i.isLt j.isLt he)
  have hc := (cycleGraph.isCycle_cycle (n := l)).map hinj
  obtain ⟨i, j, hij, hj, hp', hd, hd', ha⟩ := hG.2 _ _ hc
    (by rw [Nat.even_iff]; simpa using hp) (by simpa using hn)
  simp only [Walk.length_map, cycleGraph.length_cycle, Nat.odd_iff] at hj hd' hp'
  rw [Walk.getVert_map, Walk.getVert_map, cycleGraph.getVert_cycle (by omega),
    cycleGraph.getVert_cycle (by omega)] at ha
  let rev (i : ℕ) := if i = 0 then 0 else l + 3 - i
  have hr (k : ℕ) (hk : k < l + 3) : (l + 3 - k) % (l + 3) = rev k := by
    by_cases hk' : k = 0
    · simp [hk', rev]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [rev, hk']
  change G.Adj (f ((l + 3 - i) % (l + 3))) (f ((l + 3 - j) % (l + 3))) at ha
  rw [hr _ (by omega), hr _ hj] at ha
  have hnear := (h (rev i) (rev j) (by unfold rev; split <;> omega)
    (by unfold rev; split <;> omega) (by unfold rev; split_ifs <;> omega)).mp (.inr ha)
  unfold Next rev at hnear
  rw [ite_eq_right (show j ≠ 0 by omega)] at hnear
  split at hnear <;> omega

private lemma odd_route (hG : IsStronglyChordal G) (hab : Near G a b) (hbc : Near G b c)
    (hdc : Near G d c) {f : ℕ → V} (hr : Route G a b c d m f) (hm : m % 2 = 1) :
    Near G a d := by
  by_cases he : b = c
  · subst c; exact chordal_route hG hab hdc hr
  obtain ⟨k, g, ⟨ha, hd, hs, ht⟩, hp, hmin⟩ := shortest ⟨m, f, hr, fun _ => hm⟩
  specialize hp he
  by_contra hne
  have hk : 3 ≤ k := by
    by_contra! hl
    have := hs 0 (by omega)
    rw [ha, ← show k = 0 + 1 by omega, hd] at this
    exact hne this
  let u (i : ℕ) := if i ≤ k then g i else if i = k + 1 then c else b
  apply no_hole (n := k + 3) (f := u) hG (by omega) (by omega)
  intro i j hi hj hpar
  wlog hij : i < j generalizing i j
  · have := this j i hj hi hpar.symm (by omega)
    rw [show Near G (u i) (u j) ↔ Near G (u j) (u i) from ⟨Near.symm, Near.symm⟩, this]
    unfold Next; omega
  by_cases hj' : j ≤ k
  · simp only [u, ite_eq_left hj', ite_eq_left (show i ≤ k by omega)]
    constructor
    · intro hadj
      have := hmin i j hij hj' (fun _ => hpar) hadj
      unfold Next; omega
    · intro hn
      rw [show j = i + 1 by unfold Next at hn; omega]
      exact hs _ (by omega)
  by_cases hi' : i ≤ k
  · rw [show u i = g i by simp [u, hi']]
    by_cases h₀ : i = 0
    · have hj₂ : j = k + 2 := by omega
      rw [h₀, ha, hj₂, show u (k + 2) = b by simp [u]]
      exact iff_of_true hab (by unfold Next; omega)
    by_cases h₁ : i = k
    · have hj₁ : j = k + 1 := by omega
      rw [h₁, hd, hj₁, show u (k + 1) = c by simp [u]]
      exact iff_of_true hdc (by unfold Next; omega)
    have hu : u j = if i % 2 = 0 then b else c := by
      unfold u; split_ifs <;> first | rfl | omega
    rw [hu]
    exact iff_of_false (ht i (by omega) (by omega)) (by unfold Next; omega)
  rw [show i = k + 1 by omega, show j = k + 2 by omega, show u (k + 1) = c by simp [u],
    show u (k + 2) = b by simp [u]]
  exact iff_of_true hbc.symm (by unfold Next; omega)

private lemma extend_route {f : ℕ → V} (h : Route G a b c d m f) {y : V} (hy : Near G d y)
    (hd : m ≠ 0 → ¬Near G d (if m % 2 = 0 then b else c)) :
    ∃ g, Route G a b c y (m + 1) g := by
  obtain ⟨ha, he, hs, ht⟩ := h
  refine ⟨fun i => if i ≤ m then f i else y, by simp [ha], by simp, ?_, ?_⟩
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · simpa [he] using hy
    · simpa only [ite_eq_left hlt.le, ite_eq_left (show i + 1 ≤ m from hlt)] using hs _ hlt
  · intro i hi hi'
    simp only [ite_eq_left (Nat.le_of_lt_succ hi')]
    rcases (Nat.le_of_lt_succ hi').eq_or_lt with rfl | hlt
    · rw [he]; exact hd (by omega)
    · exact ht _ hi hlt

private def Separated (G : SimpleGraph V) : Prop :=
  ∀ a b c, Near G a b → Near G b c → ∃ S T : V → Prop, S a ∧ ∀ x y,
    (S x → (x = a ∨ ¬Near G x b) → Near G x y → T y) ∧
    (T x → ¬Near G x c → Near G x y → S y) ∧
    (T x ∨ (b = c ∧ S x) → Near G x c → Near G a x)

private lemma separated (hG : IsStronglyChordal G) : Separated G := by
  intro a b c hab hbc
  let R (p : ℕ) (x : V) := ∃ m f, Route G a b c x m f ∧ m % 2 = p
  have base : Route G a b c a 0 (fun _ => a) := ⟨rfl, rfl, by simp, by simp⟩
  refine ⟨R 0, R 1, ⟨0, _, base, rfl⟩, ?_⟩
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, f, hr, hm⟩ (rfl | hn) hy
    · obtain ⟨g, hg⟩ := extend_route base hy (by simp)
      exact ⟨1, g, hg, rfl⟩
    · obtain ⟨g, hg⟩ := extend_route hr hy (fun _ => by simpa [hm] using hn)
      exact ⟨_, g, hg, by omega⟩
  · rintro ⟨m, f, hr, hm⟩ hn hy
    obtain ⟨g, hg⟩ := extend_route hr hy (fun _ => by simpa [hm] using hn)
    exact ⟨_, g, hg, by omega⟩
  · rintro (⟨m, f, hr, hm⟩ | ⟨rfl, m, f, hr, -⟩) hx
    · exact odd_route hG hab hbc hx hr hm
    · exact chordal_route hG hab hx hr

private lemma Separated.route (h : Separated G) (hab : Near G a b) (hbc : Near G b c)
    (hdc : Near G d c) {f : ℕ → V} (hr : Route G a b c d m f) (hm : b = c ∨ m % 2 = 1) :
    Near G a d := by
  obtain ⟨S, T, hs, step⟩ := h a b c hab hbc
  obtain ⟨ha, hd, he, ht⟩ := hr
  have reach (i) (hi : i ≤ m) : if i % 2 = 0 then S (f i) else T (f i) := by
    induction i with
    | zero => simpa [ha] using hs
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨l, r, -⟩ := step (f i) (f (i + 1))
      by_cases hp : i % 2 = 0
      · rw [ite_eq_left hp] at ih
        rw [ite_eq_right (show (i + 1) % 2 ≠ 0 by omega)]
        apply l ih _ (he i hi)
        by_cases h₀ : i = 0
        · exact .inl (by rw [h₀, ha])
        · exact .inr (by simpa [hp] using ht i (by omega) hi)
      · rw [ite_eq_right hp] at ih
        rw [ite_eq_left (show (i + 1) % 2 = 0 by omega)]
        exact r ih (by simpa [hp] using ht i (by omega) hi) (he i hi)
  have last := reach m le_rfl
  rw [hd] at last
  apply (step d d).2.2 _ hdc
  split at last
  · exact .inr ⟨hm.resolve_right (by omega), last⟩
  · exact .inl last

private lemma Separated.strong (h : Separated G) : IsStronglyChordal G := by
  constructor
  · rintro k hk ⟨e⟩
    let f (i : ℕ) := e ⟨i % k, Nat.mod_lt _ (by omega)⟩
    have pair (i j) (hi : i < k) (hj : j < k) (hne : i ≠ j) :
        Near G (f i) (f j) ↔ Next k i j := by
      simp only [Near, f, e.injective.eq_iff, e.map_rel_iff, cycle_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hne, Ne, not_false_eq_true, and_true, false_or]
    have edge (i j) (hi : i < k) (hj : j < k) (hn : Next k i j) :=
      (pair i j hi hj (by unfold Next at hn; omega)).mpr hn
    have hr : Route G (f 0) (f (k - 1)) (f (k - 1)) (f (k - 2)) (k - 2) f := by
      refine ⟨rfl, rfl, fun i hi => edge _ _ (by omega) (by omega) (by unfold Next; omega), ?_⟩
      intro i hi hi'
      rw [ite_self, pair _ _ (by omega) (by omega) (by omega)]; unfold Next; omega
    have hn := h.route (edge _ _ (by omega) (by omega) (by unfold Next; omega)) (.inl rfl)
      (edge _ _ (by omega) (by omega) (by unfold Next; omega)) hr (.inl rfl)
    rw [pair _ _ (by omega) (by omega) (by omega)] at hn
    unfold Next at hn; omega
  · intro v p hc hp hn
    rw [Nat.even_iff] at hp
    by_contra hno
    have far (i j) (hij : i < j) (hj : j < p.length) (hodd : (j - i) % 2 = 1)
        (hl : 3 ≤ j - i) (hu : j - i + 3 ≤ p.length) : ¬Near G (p.getVert i) (p.getVert j) := by
      rintro (he | ha)
      · exact hij.ne (hc.getVert_injOn' (by rw [Set.mem_Iio]; omega)
          (by rw [Set.mem_Iio]; omega) he)
      · exact hno ⟨i, j, hij, hj, Nat.odd_iff.mpr hodd, hl, hu, ha⟩
    have edge (i) (hi : i < p.length) : Near G (p.getVert i) (p.getVert (i + 1)) :=
      .inr (p.adj_getVert_succ hi)
    have hr : Route G (p.getVert 0) (p.getVert (p.length - 1)) (p.getVert (p.length - 2))
        (p.getVert (p.length - 3)) (p.length - 3) p.getVert := by
      refine ⟨rfl, rfl, fun i hi => edge i (by omega), ?_⟩
      intro i hi hi'
      split <;> apply far <;> omega
    have hab := (edge (p.length - 1) (by omega)).symm
    have hbc := (edge (p.length - 2) (by omega)).symm
    have hdc := edge (p.length - 3) (by omega)
    rw [show p.length - 1 + 1 = p.length by omega,
      p.getVert_length.trans p.getVert_zero.symm] at hab
    rw [show p.length - 2 + 1 = p.length - 1 by omega] at hbc
    rw [show p.length - 3 + 1 = p.length - 2 by omega] at hdc
    exact far 0 (p.length - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (h.route hab hbc hdc hr (.inr (by omega)))

/-- **Strong chordality via two separating sets.** Write `N` for equality or adjacency.
A graph is strongly chordal exactly when for each `a, b, c` with `N a b` and `N b c` there
are sets `S, T` satisfying these rules: `a` lies in `S`; from `a` or a member of `S` outside
the closed neighbourhood of `b`, every `N`-step lands in `T`; from a member of `T` outside
the closed neighbourhood of `c`, every `N`-step lands in `S`. Members of `T` near `c` must
be near `a`, as must members of `S` near `c` if `b = c`. -/
public theorem isStronglyChordal_iff_separating_sets (G : SimpleGraph V) :
    IsStronglyChordal G ↔
      let N := fun x y => x = y ∨ G.Adj x y
      ∀ a b c, N a b → N b c → ∃ S T : V → Prop, S a ∧ ∀ x y,
        (S x → (x = a ∨ ¬N x b) → N x y → T y) ∧
        (T x → ¬N x c → N x y → S y) ∧
        (T x ∨ (b = c ∧ S x) → N x c → N a x) :=
  ⟨separated, Separated.strong⟩

end MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
