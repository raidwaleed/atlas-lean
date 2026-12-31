/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Threads
import Mathlib.Tactic

/-!
# Long runs on the edges of a cube

Let `n` be the number of sites between the two corners of an edge of a cube. A path of `n + 1` sites
on the edges contains a corner. Hence three disjoint paths with `c * (n + 1) + n` sites each, where
the numbers `c` add up to the number `8` of corners, contain all corners and fill all edges but one.
The free edge does not end at the corner next to an end of one of the paths, because that corner
has only three neighbours in the cube.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open StatMech.Lattice Finset

/- The sites on the edges of the cube of side `m`, corners included. -/
structure Rim (m : ℕ) (x : Site 3) : Prop where
  cube : InCube 0 m x
  extreme : ∃ j k, j ≠ k ∧ Extreme m (x j) ∧ Extreme m (x k)

/- The corners of the cube. -/
def Corner (m : ℕ) (x : Site 3) : Prop := ∀ j, Extreme m (x j)

/- The extreme coordinate named by a bit. -/
def bit (m : ℕ) (u : Bool) : ℤ := if u then m - 1 else 0

/- An edge is named by its direction and by the two coordinates it fixes. These are the sites
between its corners. -/
structure On (m : ℕ) (e : Fin 3 × Bool × Bool) (x : Site 3) : Prop where
  pos : 1 ≤ x e.1
  lt : x e.1 ≤ m - 2
  left : x (e.1 + 1) = bit m e.2.1
  right : x (e.1 + 2) = bit m e.2.2

variable {m : ℕ}

private theorem extreme_iff (t : ℤ) : Extreme m t ↔ ∃ u, t = bit m u := by
  simp [Extreme, bit]

private theorem bit_inj (hm : 2 ≤ m) {u v : Bool} (h : bit m u = bit m v) : u = v := by
  cases u <;> cases v <;> simp [bit] at h ⊢ <;> omega

private theorem site_ext {a : Fin 3} {x y : Site 3} (h₀ : x a = y a) (h₁ : x (a + 1) = y (a + 1))
    (h₂ : x (a + 2) = y (a + 2)) : x = y :=
  funext fun l => by rcases axes a l with rfl | rfl | rfl <;> assumption

/- A sum over the three directions, counted from `a`. -/
theorem sum_axes (a : Fin 3) {M : Type} [AddCommMonoid M] (g : Fin 3 → M) :
    ∑ l, g l = g a + g (a + 1) + g (a + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases a
  · rfl
  · change _ = g 1 + g 2 + g 0
    abel
  · change _ = g 2 + g 0 + g 1
    abel

private theorem not_extreme {t : ℤ} (h₁ : 1 ≤ t) (h₂ : t ≤ m - 2) : ¬Extreme m t := by
  unfold Extreme; omega

private theorem On.not_corner {e : Fin 3 × Bool × Bool} {x : Site 3} (h : On m e x) : ¬Corner m x :=
  fun k => not_extreme h.pos h.lt (k e.1)

private theorem On.unique (hm : 2 ≤ m) {e e' : Fin 3 × Bool × Bool} {x : Site 3} (h : On m e x)
    (h' : On m e' x) : e = e' := by
  obtain ⟨a, u, v⟩ := e
  obtain ⟨a', u', v'⟩ := e'
  have ha : a = a' := by
    have hn := not_extreme h.pos h.lt
    rcases axes a' a with k | k | k
    · exact k
    · exact (hn ((extreme_iff _).mpr ⟨u', k ▸ h'.left⟩)).elim
    · exact (hn ((extreme_iff _).mpr ⟨v', k ▸ h'.right⟩)).elim
  subst ha
  exact Prod.ext rfl (Prod.ext (bit_inj hm (h.left.symm.trans h'.left))
    (bit_inj hm (h.right.symm.trans h'.right)))

private theorem Rim.eq_of_not_extreme {x : Site 3} (h : Rim m x) {a b : Fin 3}
    (ha : ¬Extreme m (x a)) (hb : ¬Extreme m (x b)) : a = b := by
  obtain ⟨-, j, k, hjk, hj, hk⟩ := h
  have hd : ∀ a b j k : Fin 3, j ≠ k → j ≠ a → k ≠ a → j ≠ b → k ≠ b → a = b := by decide
  refine hd a b j k hjk ?_ ?_ ?_ ?_ <;> rintro rfl <;> contradiction

private theorem Rim.on_edge {x : Site 3} (h : Rim m x) (hx : ¬Corner m x) : ∃ e, On m e x := by
  simp only [Corner, not_forall] at hx
  obtain ⟨a, ha⟩ := hx
  have hd : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide
  obtain ⟨u, hu⟩ := (extreme_iff _).mp (not_not.mp fun k => (hd a).1 (h.eq_of_not_extreme ha k))
  obtain ⟨v, hv⟩ := (extreme_iff _).mp (not_not.mp fun k => (hd a).2 (h.eq_of_not_extreme ha k))
  have := h.cube a
  unfold Extreme at ha
  simp only [Pi.zero_apply] at this
  exact ⟨(a, u, v), by dsimp only; omega, by dsimp only; omega, hu, hv⟩

private theorem On.adj (hm : 4 ≤ m) {e : Fin 3 × Bool × Bool} {x y : Site 3} (h : On m e x)
    (hy : Rim m y) (hn : ¬Corner m y) (hxy : (hypercubicLattice 3).Adj x y) : On m e y := by
  obtain ⟨e', h'⟩ := hy.on_edge hn
  obtain ⟨a, u, v⟩ := e
  have hxy : ∑ l, (x l - y l).natAbs = 1 := hxy
  rw [sum_axes a] at hxy
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  dsimp only at h₁ h₂ h₃ h₄
  have hd : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide
  -- A step in one of the two other directions would leave the edges.
  have side (l : Fin 3) (hl : a ≠ l) (w : Bool) (hw : x l = bit m w) (hal : x a = y a)
      (hs : (x l - y l).natAbs = 1) : False := by
    have hc := hy.cube l
    simp only [Pi.zero_apply] at hc
    refine hl (hy.eq_of_not_extreme (hal ▸ not_extreme h₁ h₂) ?_)
    unfold Extreme
    cases w <;> simp only [bit, Bool.false_eq_true, ite_false, ite_true] at hw <;> omega
  have e₁ : x (a + 1) = y (a + 1) := by
    by_contra k
    exact side _ (hd a).1 u h₃ (by omega) (by omega)
  have e₂ : x (a + 2) = y (a + 2) := by
    by_contra k
    exact side _ (hd a).2 v h₄ (by omega) (by omega)
  have hna : ¬Extreme m (y a) := fun k => hn fun l => by
    rcases axes a l with rfl | rfl | rfl
    · exact k
    · exact (extreme_iff _).mpr ⟨u, e₁ ▸ h₃⟩
    · exact (extreme_iff _).mpr ⟨v, e₂ ▸ h₄⟩
  have hc := hy.cube a
  unfold Extreme at hna
  simp only [Pi.zero_apply] at hc
  exact ⟨by dsimp only; omega, by dsimp only; omega, e₁ ▸ h₃, e₂ ▸ h₄⟩

/- A path on the edges that meets no corner stays on one edge. -/
private theorem on_of_path (hm : 4 ≤ m) {s : ℕ → Site 3} {n : ℕ} (hn : 0 < n)
    (hr : ∀ i < n, Rim m (s i)) (hc : ∀ i < n, ¬Corner m (s i))
    (hs : ∀ i, i + 1 < n → (hypercubicLattice 3).Adj (s i) (s (i + 1))) :
    ∃ e, ∀ i < n, On m e (s i) := by
  obtain ⟨e, he⟩ := (hr 0 hn).on_edge (hc 0 hn)
  refine ⟨e, fun i hi => ?_⟩
  induction i with
  | zero => exact he
  | succ i ih => exact (ih (by omega)).adj hm (hr _ hi) (hc _ hi) (hs i hi)

theorem On.eq_of_pos {e : Fin 3 × Bool × Bool} {x y : Site 3} (hx : On m e x)
    (hy : On m e y) (h : x e.1 = y e.1) : x = y :=
  site_ext h (hx.left.trans hy.left.symm) (hx.right.trans hy.right.symm)

/- A path of `m - 1` edge sites meets a corner. -/
private theorem exists_corner (hm : 4 ≤ m) {s : ℕ → Site 3} (hr : ∀ i < m - 1, Rim m (s i))
    (hs : ∀ i, i + 1 < m - 1 → (hypercubicLattice 3).Adj (s i) (s (i + 1)))
    (hi : ∀ i j, i < m - 1 → j < m - 1 → s i = s j → i = j) : ∃ i < m - 1, Corner m (s i) := by
  by_contra! hc
  obtain ⟨e, he⟩ := on_of_path hm (by omega) hr hc hs
  have := card_le_card_of_injOn (s := range (m - 1)) (t := Icc (1 : ℤ) (m - 2)) (fun i => s i e.1)
    (fun i hi => mem_Icc.mpr ⟨(he i (mem_range.mp hi)).pos, (he i (mem_range.mp hi)).lt⟩)
    fun i h j k hij => hi i j (mem_range.mp h) (mem_range.mp k)
      ((he i (mem_range.mp h)).eq_of_pos (he j (mem_range.mp k)) hij)
  rw [card_range, Int.card_Icc] at this
  omega

/- Distinct sites on an edge, `m - 2` in number, fill it. -/
private theorem fills (hm : 4 ≤ m) {s : ℕ → Site 3} {e : Fin 3 × Bool × Bool}
    (he : ∀ i < m - 2, On m e (s i)) (hi : ∀ i j, i < m - 2 → j < m - 2 → s i = s j → i = j)
    {x : Site 3} (hx : On m e x) : ∃ i < m - 2, s i = x := by
  have h := surj_on_of_inj_on_of_card_le (s := range (m - 2)) (t := Icc (1 : ℤ) (m - 2))
    (fun i _ => s i e.1)
    (fun i hi => mem_Icc.mpr ⟨(he i (mem_range.mp hi)).pos, (he i (mem_range.mp hi)).lt⟩)
    (fun i j h k hij => hi i j (mem_range.mp h) (mem_range.mp k)
      ((he i (mem_range.mp h)).eq_of_pos (he j (mem_range.mp k)) hij))
    (by rw [card_range, Int.card_Icc]; omega) (x e.1) (mem_Icc.mpr ⟨hx.pos, hx.lt⟩)
  obtain ⟨i, h, hix⟩ := h
  exact ⟨i, mem_range.mp h, (he i (mem_range.mp h)).eq_of_pos hx hix.symm⟩

/- Different heights with steps of one form a progression. -/
private theorem progression {t : ℕ → ℤ} {n : ℕ} (hs : ∀ i, i + 1 < n → (t i - t (i + 1)).natAbs = 1)
    (hi : ∀ i j, i < n → j < n → t i = t j → i = j) :
    (∀ i < n, t i = t 0 + i) ∨ ∀ i < n, t i = t 0 - i := by
  rcases le_or_gt n 1 with hn | hn
  · exact .inl fun i hi => by simp [show i = 0 by omega]
  have h₀ : (t 0 - t 1).natAbs = 1 := hs 0 hn
  have key (σ : ℤ) (h₁ : t 1 = t 0 + σ) : ∀ i < n, t i = t 0 + σ * i := by
    have hσ : σ.natAbs = 1 := by omega
    have two : ∀ i, i + 1 < n → t i = t 0 + σ * i ∧ t (i + 1) = t 0 + σ * (i + 1 : ℕ) := by
      intro i
      induction i with
      | zero => intro _; simp [h₁]
      | succ i ih =>
        intro hin
        obtain ⟨h₂, h₃⟩ := ih (by omega)
        have h₄ := hs _ hin
        have h₅ : t i ≠ t (i + 1 + 1) := fun h => by have := hi _ _ (by omega) hin h; omega
        refine ⟨h₃, ?_⟩
        push_cast at h₂ h₃ ⊢
        rcases Int.natAbs_eq_iff.mp hσ with rfl | rfl <;> push_cast at * <;> omega
    intro i hin
    cases i with
    | zero => simp
    | succ i => exact (two i hin).2
  rcases Int.natAbs_eq_iff.mp h₀ with h | h
  · refine .inr fun i hin => ?_
    rw [key (-1) (by push_cast at h; omega) i hin]; ring
  · refine .inl fun i hin => ?_
    rw [key 1 (by push_cast at h; omega) i hin]; ring

/- Three disjoint paths on the edges of the cube whose lengths leave no choice. Path `k` has
`c k` corners, one after each `m - 2` other sites, and `m - 2` sites after the last one. -/
structure Long (m : ℕ) (c : Fin 3 → ℕ) (s : Fin 3 → ℕ → Site 3) : Prop where
  corners : ∑ k, c k = 8
  rim : ∀ k i, i < c k * (m - 1) + (m - 2) → Rim m (s k i)
  step : ∀ k i, i + 1 < c k * (m - 1) + (m - 2) → (hypercubicLattice 3).Adj (s k i) (s k (i + 1))
  inj : ∀ k i k' i', i < c k * (m - 1) + (m - 2) → i' < c k' * (m - 1) + (m - 2) →
    s k i = s k' i' → k = k' ∧ i = i'

namespace Long

variable {c : Fin 3 → ℕ} {s : Fin 3 → ℕ → Site 3}

/- A corner of the cube is named by three bits. -/
private theorem corner_card {ι : Type} [Fintype ι] (f : ι → Site 3)
    (hf : Function.Injective f) (hc : ∀ i, Corner m (f i)) :
    Fintype.card ι ≤ 8 ∧ (Fintype.card ι = 8 → ∀ x, Corner m x → ∃ i, f i = x) := by
  choose g hg using fun i l => (extreme_iff _).mp (hc i l)
  have hgi : Function.Injective g := fun i j h => hf (funext fun l => by rw [hg, hg, h])
  have h8 : Fintype.card (Fin 3 → Bool) = 8 := by simp
  refine ⟨h8 ▸ Fintype.card_le_of_injective g hgi, fun h x hx => ?_⟩
  choose v hv using fun l => (extreme_iff _).mp (hx l)
  obtain ⟨i, rfl⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, h.trans h8.symm⟩).2 v
  exact ⟨i, funext fun l => by rw [hg, hv]⟩

private theorem stretch_le {k : Fin 3} {q : ℕ} (hq : q ≤ c k) :
    q * (m - 1) ≤ c k * (m - 1) := Nat.mul_le_mul_right _ hq

/- The stretches of `m - 2` sites before, between and after the places for corners contain no
corner. Otherwise the paths would contain nine corners. -/
private theorem not_corner (h : Long m c s) (hm : 4 ≤ m) {k₀ : Fin 3} {q₀ j₀ : ℕ} (hq₀ : q₀ ≤ c k₀)
    (hj₀ : j₀ < m - 2) : ¬Corner m (s k₀ (q₀ * (m - 1) + j₀)) := by
  intro hcor
  -- Windows of `m - 1` sites that avoid the stretch `q₀` of the path `k₀`.
  let w (x : Σ k, Fin (c k)) : ℕ :=
    x.2.1 * (m - 1) + if x.1 = k₀ ∧ q₀ ≤ x.2.1 then m - 2 else 0
  have hw (x) : w x + (m - 1) ≤ c x.1 * (m - 1) + (m - 2) := by
    have := stretch_le (m := m) (c := c) (k := x.1) (show x.2.1 + 1 ≤ c x.1 from x.2.2)
    rw [Nat.succ_mul] at this
    simp only [w]
    split_ifs <;> omega
  have hex (x : Σ k, Fin (c k)) : ∃ i, w x ≤ i ∧ i < w x + (m - 1) ∧ Corner m (s x.1 i) := by
    have := hw x
    obtain ⟨i, hi, hx⟩ := exists_corner hm (s := fun i => s x.1 (w x + i))
      (fun i hi => h.rim _ _ (by omega)) (fun i hi => h.step _ _ (by omega))
      fun i j hi hj hij => by have := (h.inj _ _ _ _ (by omega) (by omega) hij).2; omega
    exact ⟨w x + i, by omega, by omega, hx⟩
  choose t ht₁ ht₂ ht₃ using hex
  have hlast := stretch_le (m := m) (c := c) hq₀
  have hne (x : Σ k, Fin (c k)) : s x.1 (t x) ≠ s k₀ (q₀ * (m - 1) + j₀) := by
    intro he
    have := hw x
    have := ht₁ x
    have := ht₂ x
    obtain ⟨hk, hi⟩ := h.inj _ _ _ _ (by omega) (by omega) he
    simp only [w, hk, true_and] at *
    split_ifs at * with hq
    · have := Nat.mul_le_mul_right (m - 1) hq
      omega
    · have := Nat.mul_le_mul_right (m - 1) (show x.2.1 + 1 ≤ q₀ by omega)
      rw [Nat.succ_mul] at this
      omega
  have hinj : Function.Injective fun x : Σ k, Fin (c k) => s x.1 (t x) := by
    rintro ⟨k, q⟩ ⟨k', q'⟩ he
    have := hw ⟨k, q⟩
    have := ht₂ ⟨k, q⟩
    have := hw ⟨k', q'⟩
    have := ht₂ ⟨k', q'⟩
    obtain ⟨hk, hi⟩ := h.inj _ _ _ _ (by dsimp only at *; omega) (by dsimp only at *; omega) he
    dsimp only at hk
    subst hk
    have apart (q q' : Fin (c k)) (hlt : q < q') : w ⟨k, q⟩ + (m - 1) ≤ w ⟨k, q'⟩ := by
      have := Nat.mul_le_mul_right (m - 1) (show q.1 + 1 ≤ q'.1 from hlt)
      rw [Nat.succ_mul] at this
      have : q.1 < q'.1 := hlt
      simp only [w]
      split_ifs <;> omega
    have := ht₁ ⟨k, q⟩
    have := ht₁ ⟨k, q'⟩
    rcases lt_trichotomy q q' with hlt | rfl | hlt
    · have := apart _ _ hlt; dsimp only at *; omega
    · rfl
    · have := apart _ _ hlt; dsimp only at *; omega
  have := (corner_card (m := m) (fun x : Option (Σ k, Fin (c k)) =>
    x.elim (s k₀ (q₀ * (m - 1) + j₀)) fun x => s x.1 (t x)) ?_ ?_).1
  · rw [Fintype.card_option, Fintype.card_sigma] at this
    simp only [Fintype.card_fin, h.corners] at this
    omega
  · rintro (_ | x) (_ | y) he
    · rfl
    · exact (hne y he.symm).elim
    · exact (hne x he).elim
    · exact congrArg some (hinj he)
  · rintro (_ | x)
    · exact hcor
    · exact ht₃ x

/- The places for corners hold all corners of the cube. -/
private theorem corner_iff (h : Long m c s) (hm : 4 ≤ m) (x : Site 3) :
    Corner m x ↔ ∃ k q, q < c k ∧ s k (q * (m - 1) + (m - 2)) = x := by
  have hlen {k : Fin 3} {q : ℕ} (hq : q < c k) :
      q * (m - 1) + (m - 1) ≤ c k * (m - 1) := by
    have := stretch_le (m := m) (c := c) (k := k) (show q + 1 ≤ c k from hq)
    rwa [Nat.succ_mul] at this
  have hc (k : Fin 3) (q : ℕ) (hq : q < c k) : Corner m (s k (q * (m - 1) + (m - 2))) := by
    have := hlen hq
    obtain ⟨i, hi, hx⟩ := exists_corner hm (s := fun i => s k (q * (m - 1) + i))
      (fun i hi => h.rim _ _ (by omega)) (fun i hi => h.step _ _ (by omega))
      fun i j hi hj hij => by have := (h.inj _ _ _ _ (by omega) (by omega) hij).2; omega
    rcases Nat.lt_or_ge i (m - 2) with hlt | hge
    · exact (h.not_corner hm hq.le hlt hx).elim
    · rwa [show i = m - 2 by omega] at hx
  refine ⟨fun hx => ?_, fun ⟨k, q, hq, hx⟩ => hx ▸ hc k q hq⟩
  have hinj : Function.Injective fun x : Σ k, Fin (c k) => s x.1 (x.2 * (m - 1) + (m - 2)) := by
    rintro ⟨k, q⟩ ⟨k', q'⟩ he
    have := hlen q.2
    have := hlen q'.2
    obtain ⟨hk, hi⟩ := h.inj _ _ _ _ (by dsimp only at *; omega) (by dsimp only at *; omega) he
    dsimp only at hk
    subst hk
    dsimp only at hi
    have := Nat.eq_of_mul_eq_mul_right (show 0 < m - 1 by omega) (Nat.add_right_cancel hi)
    rw [Fin.ext this]
  obtain ⟨⟨k, q⟩, hkq⟩ :=
    (corner_card _ hinj fun x => hc _ _ x.2.2).2 (by simp [h.corners]) x hx
  exact ⟨k, q, q.2, hkq⟩

/- The paths fill all edges but one: all other sites on the edges of the cube are on the same edge
`e`, and no site of a path is on this edge. -/
theorem free_edge (h : Long m c s) (hm : 4 ≤ m) : ∃ e,
    (∀ x, Rim m x → (∀ k i, i < c k * (m - 1) + (m - 2) → s k i ≠ x) → On m e x) ∧
      ∀ k i, i < c k * (m - 1) + (m - 2) → ¬On m e (s k i) := by
  have hlen (y : Σ k, Fin (c k + 1)) :
      y.2.1 * (m - 1) + (m - 2) ≤ c y.1 * (m - 1) + (m - 2) :=
    Nat.add_le_add_right (stretch_le (Nat.lt_succ_iff.mp y.2.2)) _
  have hon (y : Σ k, Fin (c k + 1)) : ∃ e, ∀ j < m - 2, On m e (s y.1 (y.2 * (m - 1) + j)) := by
    have := hlen y
    exact on_of_path hm (by omega) (fun i hi => h.rim _ _ (by omega))
      (fun i hi => h.not_corner hm (Nat.lt_succ_iff.mp y.2.2) hi)
      fun i hi => h.step _ _ (by omega)
  choose e he using hon
  have hfill (y) {x : Site 3} (hx : On m (e y) x) :
      ∃ j < m - 2, s y.1 (y.2 * (m - 1) + j) = x := by
    have := hlen y
    exact fills hm (he y) (fun i j hi hj hij => by
      have := (h.inj _ _ _ _ (by omega) (by omega) hij).2; omega) hx
  have hinj : Function.Injective e := by
    rintro ⟨k, q⟩ ⟨k', q'⟩ hee
    have := hlen ⟨k, q⟩
    have := hlen ⟨k', q'⟩
    obtain ⟨j, hj, hjs⟩ := hfill ⟨k', q'⟩ (hee ▸ he ⟨k, q⟩ 0 (by omega))
    obtain ⟨hk, hi⟩ := h.inj _ _ _ _ (by dsimp only at *; omega) (by dsimp only at *; omega) hjs
    dsimp only at hk
    subst hk
    dsimp only at hi
    have hqq : q.1 = q'.1 := by
      have := congrArg (· / (m - 1)) hi
      simp only [Nat.add_zero] at this
      rwa [mul_comm q'.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero,
        Nat.mul_div_cancel _ (by omega), eq_comm] at this
    rw [Fin.ext hqq]
  -- The eleven stretches fill eleven of the twelve edges.
  have hcard : (univ.image e)ᶜ.card = 1 := by
    rw [card_compl, card_image_of_injective _ hinj, card_univ, Fintype.card_sigma]
    simp only [Fintype.card_fin, sum_add_distrib, h.corners]
    simp
  obtain ⟨f, hf⟩ := card_eq_one.mp hcard
  have hfree (g) : g ∉ univ.image e ↔ g = f := by
    rw [← mem_compl, hf, mem_singleton]
  refine ⟨f, fun x hx hs => ?_, fun k i hi hon => ?_⟩
  · have hnc : ¬Corner m x := fun hcor => by
      obtain ⟨k, q, hq, hkq⟩ := (h.corner_iff hm x).mp hcor
      have := stretch_le (m := m) (c := c) (k := k) hq.le
      have := stretch_le (m := m) (c := c) (k := k) (show q + 1 ≤ c k from hq)
      rw [Nat.succ_mul] at this
      exact hs k _ (by omega) hkq
    obtain ⟨g, hg⟩ := hx.on_edge hnc
    have : g = f := (hfree g).mp fun hmem => by
      obtain ⟨y, -, rfl⟩ := mem_image.mp hmem
      obtain ⟨j, hj, hjs⟩ := hfill y hg
      have := hlen y
      exact hs _ _ (by omega) hjs
    exact this ▸ hg
  · -- A site of a path is a corner or on one of the stretches.
    have hq : i / (m - 1) ≤ c k := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
      omega
    have hd := Nat.div_add_mod' i (m - 1)
    have hr := Nat.mod_lt i (show 0 < m - 1 by omega)
    rcases Nat.lt_or_ge (i % (m - 1)) (m - 2) with hlt | hge
    · have := he ⟨k, ⟨i / (m - 1), Nat.lt_succ_iff.mpr hq⟩⟩ _ hlt
      dsimp only at this
      rw [hd] at this
      have hu := this.unique (by omega) hon
      exact (hfree f).mpr rfl (hu ▸ mem_image_of_mem _ (mem_univ _))
    · refine hon.not_corner ((h.corner_iff hm _).mpr ⟨k, i / (m - 1), ?_, ?_⟩)
      · refine lt_of_le_of_ne hq fun hqc => ?_
        rw [hqc] at hd
        omega
      · rw [← show i % (m - 1) = m - 2 by omega, hd]

/- The first and the last site of a path are at an end of an edge. -/
private theorem end_on (h : Long m c s) (hm : 4 ≤ m) {k : Fin 3} {i : ℕ}
    (hi : i = 0 ∨ i = c k * (m - 1) + (m - 3)) :
    ∃ g, On m g (s k i) ∧ (s k i g.1 = 1 ∨ s k i g.1 = m - 2) := by
  have key (q : ℕ) (hq : q ≤ c k) : ∃ g, (∀ j < m - 2, On m g (s k (q * (m - 1) + j))) ∧
      ∀ j, j = 0 ∨ j = m - 3 →
        s k (q * (m - 1) + j) g.1 = 1 ∨ s k (q * (m - 1) + j) g.1 = m - 2 := by
    have := stretch_le (m := m) (c := c) hq
    obtain ⟨g, hg⟩ := on_of_path hm (s := fun j => s k (q * (m - 1) + j)) (n := m - 2) (by omega)
      (fun i hi => h.rim _ _ (by omega)) (fun i hi => h.not_corner hm hq hi)
      fun i hi => h.step _ _ (by omega)
    have hp := progression (t := fun j => s k (q * (m - 1) + j) g.1) (n := m - 2)
      (fun j hj => ?_) fun i j hi hj hij => ?_
    · have h₀ := hg 0 (by omega)
      have h₁ := hg (m - 3) (by omega)
      have := h₀.pos
      have := h₀.lt
      have := h₁.pos
      have := h₁.lt
      refine ⟨g, hg, ?_⟩
      rcases hp with hp | hp <;> have := hp (m - 3) (by omega) <;> rintro j (rfl | rfl) <;> omega
    · have hs := h.step k (q * (m - 1) + j) (by omega)
      have hs : ∑ l, (s k (q * (m - 1) + j) l - s k (q * (m - 1) + j + 1) l).natAbs = 1 := hs
      rw [sum_axes g.1] at hs
      have h₀ := hg j (by omega)
      have h₁ := hg (j + 1) hj
      rw [h₀.left, h₀.right] at hs
      rw [show s k (q * (m - 1) + j + 1) (g.1 + 1) = bit m g.2.1 from h₁.left,
        show s k (q * (m - 1) + j + 1) (g.1 + 2) = bit m g.2.2 from h₁.right] at hs
      simp only [sub_self, Int.natAbs_zero, add_zero] at hs
      exact hs
    · have := (h.inj _ _ _ _ (by omega) (by omega) ((hg i hi).eq_of_pos (hg j hj) hij)).2
      omega
  rcases hi with rfl | rfl
  · obtain ⟨g, hg, hj⟩ := key 0 (Nat.zero_le _)
    exact ⟨g, by simpa using hg 0 (by omega), by simpa using hj 0 (.inl rfl)⟩
  · obtain ⟨g, hg, hj⟩ := key (c k) le_rfl
    exact ⟨g, hg _ (by omega), hj _ (.inr rfl)⟩

/- The site next to a corner in direction `j`. -/
private def inward (m : ℕ) (x : Site 3) (j : Fin 3) : Site 3 :=
  Function.update x j (if x j = 0 then 1 else m - 2)

private theorem eq_inward (hm : 4 ≤ m) {x y : Site 3} (hx : Corner m x) (hy : InCube 0 m y)
    (hxy : (hypercubicLattice 3).Adj x y) : ∃ j, y = inward m x j := by
  have hxy : ∑ l, (x l - y l).natAbs = 1 := hxy
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! hne
    simp [hne] at hxy
  rw [← add_sum_erase _ _ (mem_univ j)] at hxy
  have h0 : ∑ l ∈ univ.erase j, (x l - y l).natAbs = 0 := by omega
  refine ⟨j, funext fun l => ?_⟩
  by_cases hl : l = j
  · subst hl
    have h₁ := hx l
    have h₂ := hy l
    unfold Extreme at h₁
    simp only [Pi.zero_apply] at h₂
    rw [inward, Function.update_self]
    split_ifs <;> omega
  · have := sum_eq_zero_iff.mp h0 l (mem_erase.mpr ⟨hl, mem_univ l⟩)
    rw [inward, Function.update_of_ne hl]
    omega

/- The corner next to an end of a path is not a corner of the free edge. -/
theorem end_corner (h : Long m c s) (hm : 4 ≤ m) {e : Fin 3 × Bool × Bool}
    (he : ∀ k i, i < c k * (m - 1) + (m - 2) → ¬On m e (s k i)) {k : Fin 3} {i : ℕ}
    (hi : i = 0 ∨ i = c k * (m - 1) + (m - 3)) :
    ∃ x, Corner m x ∧ (hypercubicLattice 3).Adj (s k i) x ∧
      ¬(x (e.1 + 1) = bit m e.2.1 ∧ x (e.1 + 2) = bit m e.2.2) := by
  have hd : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a := by decide
  obtain ⟨g, hg, hpos⟩ := h.end_on hm hi
  have hilt : i < c k * (m - 1) + (m - 2) := by omega
  let x : Site 3 := Function.update (s k i) g.1 (if s k i g.1 = 1 then 0 else m - 1)
  have hx : Corner m x := fun l => by
    rcases axes g.1 l with rfl | rfl | rfl
    · simp only [x, Function.update_self]
      unfold Extreme
      split_ifs <;> simp
    · simp only [x, Function.update_of_ne (hd g.1).1]
      exact (extreme_iff _).mpr ⟨_, hg.left⟩
    · simp only [x, Function.update_of_ne (hd g.1).2]
      exact (extreme_iff _).mpr ⟨_, hg.right⟩
  have hadj : (hypercubicLattice 3).Adj (s k i) x := by
    change ∑ l, (s k i l - x l).natAbs = 1
    rw [sum_axes g.1]
    simp only [x, Function.update_self, Function.update_of_ne (hd g.1).1,
      Function.update_of_ne (hd g.1).2]
    split_ifs <;> omega
  refine ⟨x, hx, hadj, fun ⟨h₁, h₂⟩ => ?_⟩
  -- Otherwise the corner has four neighbours in the cube.
  have hon : On m e (inward m x e.1) := by
    have := hx e.1
    unfold Extreme at this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inward, Function.update_self]; split_ifs <;> omega
    · rw [inward, Function.update_self]; split_ifs <;> omega
    · rwa [inward, Function.update_of_ne (hd e.1).1]
    · rwa [inward, Function.update_of_ne (hd e.1).2]
  obtain ⟨k', q, hq, hx'⟩ := (h.corner_iff hm x).mp hx
  have hqc := stretch_le (m := m) (c := c) (k := k') (show q + 1 ≤ c k' from hq)
  rw [Nat.succ_mul] at hqc
  have a₁ := h.step k' (q * (m - 1) + (m - 3)) (by omega)
  have a₂ := h.step k' (q * (m - 1) + (m - 2)) (by omega)
  rw [show q * (m - 1) + (m - 3) + 1 = q * (m - 1) + (m - 2) by omega, hx'] at a₁
  rw [hx'] at a₂
  obtain ⟨j₁, hj₁⟩ := eq_inward hm hx (h.rim _ _ hilt).cube hadj.symm
  obtain ⟨j₂, hj₂⟩ := eq_inward hm hx (h.rim _ _ (by omega)).cube a₁.symm
  obtain ⟨j₃, hj₃⟩ := eq_inward hm hx (h.rim _ _ (by omega)).cube a₂
  have h4 : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide
  rcases h4 e.1 j₁ j₂ j₃ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact he _ _ hilt (hj₁ ▸ hon)
  · exact he _ _ (by omega) (hj₂ ▸ hon)
  · exact he _ _ (by omega) (hj₃ ▸ hon)
  · obtain ⟨rfl, hii⟩ := h.inj _ _ _ _ hilt (by omega) (hj₁.trans hj₂.symm)
    omega
  · obtain ⟨rfl, hii⟩ := h.inj _ _ _ _ hilt (by omega) (hj₁.trans hj₃.symm)
    omega
  · have := (h.inj _ _ _ _ (by omega) (by omega) (hj₂.trans hj₃.symm)).2
    omega

end Long

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
