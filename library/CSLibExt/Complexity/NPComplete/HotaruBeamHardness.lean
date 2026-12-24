/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HotaruBeamDefs
import Mathlib.Data.List.Sigma
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to Hotaru Beam

Compose the reduction to exact hitting set with a construction on two pages. A cell in the
incidence matrix passes a column bit down and counts selected entries across its row. Reading
alternate rows backwards gives noncrossing clauses on either side of a line of variables.
A one-bend beam blocks the false side of each variable. A four-bend clause beam must reach
one of its contacts, so a solution determines a hitting set (`incidence_sound`).

Conversely, choose one true contact per clause and open doors on the unused legs. The remaining
walls form a forest. The paths through those doors connect the background fireflies without
touching the logic beams (`incidence_complete`). The last section compiles the static board
from the input, without computing the choices or the spanning tree.

## Connectivity of rooms

We regard each unit square of the coarse grid as a room. Its four sides can separate rooms
only along walls. Number the wall vertices away from the roots of the wall trees: at each
vertex at most one wall leads to a vertex of no greater rank. A component label that is
constant across open sides is then constant on the whole rectangle.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HotaruBeam

-- Elaborate the proofs sequentially to bound peak memory during the grid case splits.
set_option Elab.async false

private abbrev Point := ℕ × ℕ

private def inside (w h : ℕ) (p : Point) : Prop :=
  0 < p.1 ∧ p.1 < w ∧ 0 < p.2 ∧ p.2 < h

private structure Forest (w h : ℕ) (wall : Point → Point → Prop) where
  symm : ∀ {p q}, wall p q → wall q p
  interior : ∀ {p q}, wall p q → inside w h p
  height : Point → ℕ
  bound : ℕ
  bounded : ∀ p, inside w h p → height p ≤ bound
  parent : Point → Point
  rises : ∀ {p q}, wall p q → parent p ≠ q → height p < height q

private def sameAround (c : ℕ → ℕ → Prop) (p : Point) : Prop :=
  c p.1 p.2 = c (p.1 - 1) p.2 ∧ c p.1 p.2 = c p.1 (p.2 - 1) ∧
    c p.1 p.2 = c (p.1 - 1) (p.2 - 1)

/-- At a leaf, the three other sides suffice to join all four incident rooms. -/
private theorem four_faces {x y : ℕ} {c : ℕ → ℕ → Prop} (q : Point)
    (north : q ≠ (x + 1, y + 2) → c (x + 1) (y + 1) = c x (y + 1))
    (east : q ≠ (x + 2, y + 1) → c (x + 1) (y + 1) = c (x + 1) y)
    (south : q ≠ (x + 1, y) → c (x + 1) y = c x y)
    (west : q ≠ (x, y + 1) → c x (y + 1) = c x y) :
    sameAround c (x + 1, y + 1) := by
  simp only [sameAround, Nat.add_sub_cancel]
  by_cases hn : q = (x + 1, y + 2)
  · subst q
    have he := east (by simp)
    have hs := south (by simp)
    have hw := west (by simp)
    exact ⟨he.trans (hs.trans hw.symm), he, he.trans hs⟩
  by_cases he : q = (x + 2, y + 1)
  · subst q
    have hw := west (by simp)
    have hs := south (by simp)
    exact ⟨north hn, (north hn).trans (hw.trans hs.symm), (north hn).trans hw⟩
  refine ⟨north hn, east he, ?_⟩
  by_cases hw : q = (x, y + 1)
  · subst q
    exact (east he).trans (south (by simp))
  exact (north hn).trans (west hw)

/-- Peel the forest in descending order of height. This avoids choosing a planar embedding
or appealing to a duality theorem for graphs. -/
private theorem Forest.constant {w h : ℕ} {wall : Point → Point → Prop} (f : Forest w h wall)
    (c : ℕ → ℕ → Prop)
    (vert : ∀ x y, x + 1 < w → y < h → ¬wall (x + 1, y) (x + 1, y + 1) →
      c (x + 1) y = c x y)
    (horiz : ∀ x y, x < w → y + 1 < h → ¬wall (x, y + 1) (x + 1, y + 1) →
      c x (y + 1) = c x y) :
    ∀ x y, x < w → y < h → c x y = c 0 0 := by
  have around (p : Point) (hp : inside w h p) : sameAround c p := by
    induction p using WellFounded.induction (measure (fun p => f.bound - f.height p)).wf with
    | h p ih =>
      have step (q : Point) (hq : f.parent p ≠ q) (hw : wall p q) : sameAround c q := by
        have := f.bounded q (f.interior (f.symm hw))
        have := f.rises hw hq
        exact ih q (show f.bound - f.height q < f.bound - f.height p from by omega)
          (f.interior (f.symm hw))
      obtain ⟨_ | x, _ | y⟩ := p <;> simp only [inside] at hp <;> try omega
      apply four_faces (f.parent (x + 1, y + 1))
      · intro hn
        by_cases hw : wall (x + 1, y + 1) (x + 1, y + 2)
        · have ha := step _ hn hw
          simp only [sameAround, Nat.add_sub_cancel] at ha
          exact ha.2.1.symm.trans ha.2.2
        exact vert _ _ hp.2.1 hp.2.2.2 hw
      · intro he
        by_cases hw : wall (x + 1, y + 1) (x + 2, y + 1)
        · have ha := step _ he hw
          simp only [sameAround, Nat.add_sub_cancel] at ha
          exact ha.1.symm.trans ha.2.2
        exact horiz _ _ hp.2.1 hp.2.2.2 hw
      · intro hs
        by_cases hw : wall (x + 1, y) (x + 1, y + 1)
        · exact (step _ hs (f.symm hw)).1
        exact vert _ _ hp.2.1 (by omega) hw
      · intro hw
        by_cases hb : wall (x, y + 1) (x + 1, y + 1)
        · exact (step _ hw (f.symm hb)).2.1
        exact horiz _ _ (by omega) hp.2.2.2 hb
  intro x y hx hy
  induction x with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih =>
      exact (horiz 0 y hx hy (fun hw => (Nat.lt_irrefl 0) (f.interior hw).1)).trans
        (ih (by omega))
  | succ x ih =>
    refine Eq.trans ?_ (ih (by omega))
    by_cases hw : wall (x + 1, y) (x + 1, y + 1)
    · exact (around _ (f.interior hw)).1
    exact vert x y hx hy hw

private abbrev Room (w h : ℕ) := Fin w × Fin h

/-- The graph on unit squares contains just the steps across unblocked sides. -/
private def rooms (w h : ℕ) (wall : Point → Point → Prop) : SimpleGraph (Room w h) :=
  SimpleGraph.fromRel fun a b =>
    (a.1.val + 1 = b.1.val ∧ a.2 = b.2 ∧ ¬wall (b.1.val, a.2.val) (b.1.val, a.2.val + 1)) ∨
    (a.2.val + 1 = b.2.val ∧ a.1 = b.1 ∧ ¬wall (a.1.val, b.2.val) (a.1.val + 1, b.2.val))

private theorem Forest.connected {w h : ℕ} {wall : Point → Point → Prop} (f : Forest w h wall)
    (hw : 0 < w) (hh : 0 < h) : (rooms w h wall).Connected := by
  let G := rooms w h wall
  let root : Room w h := (⟨0, hw⟩, ⟨0, hh⟩)
  let c (x y : ℕ) := ∀ hx : x < w, ∀ hy : y < h, G.Reachable root (⟨x, hx⟩, ⟨y, hy⟩)
  have step {x y a b : ℕ} {hx : x < w} {hy : y < h} {ha : a < w} {hb : b < h}
      (e : G.Adj (⟨x, hx⟩, ⟨y, hy⟩) (⟨a, ha⟩, ⟨b, hb⟩)) : c a b = c x y := by
    apply propext
    exact ⟨fun h _ _ => (h ha hb).trans e.reachable.symm,
      fun h _ _ => (h hx hy).trans e.reachable⟩
  have const := f.constant c (fun x y hx hy hv => by
    apply step (hx := by omega) (hy := hy) (ha := hx) (hb := hy)
    unfold G rooms
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by simp [Prod.ext_iff, Fin.ext_iff],
      Or.inl (Or.inl ⟨rfl, rfl, hv⟩)⟩) (fun x y hx hy hv => by
    apply step (hx := hx) (hy := by omega) (ha := hx) (hb := hy)
    unfold G rooms
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by simp [Prod.ext_iff, Fin.ext_iff],
      Or.inl (Or.inr ⟨rfl, rfl, hv⟩)⟩)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root, ?_⟩
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hc : c 0 0 := fun _ _ => .rfl
  exact (const x y hx hy).mpr hc hx hy

/-- Only the exit to a room's parent needs to cross its side. The root uses no exit. -/
private theorem Forest.exits {w h : ℕ} {wall : Point → Point → Prop} (f : Forest w h wall)
    (r : Room w h) : ∃ next : Room w h → Room w h, next r = r ∧
      (∀ a, a ≠ r → (rooms w h wall).Adj a (next a)) ∧
      ∀ c : Room w h → Prop, c r → (∀ a, a ≠ r → c (next a) → c a) → ∀ a, c a := by
  classical
  let G := rooms w h wall
  have hc : G.Connected := f.connected (Nat.zero_lt_of_lt r.1.isLt) (Nat.zero_lt_of_lt r.2.isLt)
  have choice (a : Room w h) : ∃ b, (a = r → b = r) ∧
      (a ≠ r → G.Adj a b ∧ G.dist r b < G.dist r a) := by
    by_cases ha : a = r
    · exact ⟨r, fun _ => rfl, fun h => (h ha).elim⟩
    obtain ⟨b, hb, hd⟩ := SimpleGraph.exists_parent hc ha
    exact ⟨b, fun h => (ha h).elim, fun _ => ⟨hb, by omega⟩⟩
  choose next hn using choice
  refine ⟨next, (hn r).1 rfl, fun a ha => ((hn a).2 ha).1, ?_⟩
  intro c cr step a
  induction a using WellFounded.induction (measure (G.dist r)).wf with
  | h a ih =>
    by_cases ha : a = r
    · exact ha.symm ▸ cr
    exact step a ha (ih (next a) ((hn a).2 ha).2)

private def vacant (i : HotaruBeamInstance) (p : Point) : Prop :=
  p.1 < i.1.length ∧ p.2 < i.2.1.length ∧ ∀ F ∈ i.2.2, p ≠ F.1

private theorem bends_cons {p q r : Point} {d e : ℕ} (hp : IsStep p q d) (hq : IsStep q r e)
    (l : List Point) :
    bends (p :: q :: r :: l) = bends (q :: r :: l) + if d = e then 0 else 1 := by
  have turn : (p.1 + r.1 ≠ 2 * q.1 ∨ p.2 + r.2 ≠ 2 * q.2) ↔ d ≠ e := by
    simp only [IsStep, Prod.ext_iff] at hp hq
    omega
  unfold bends
  simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Nat.succ_eq_add_one, List.getD_cons_zero,
    List.getD_cons_succ, decide_eq_true_eq, turn]
  by_cases h : d = e <;> simp [h]

/-- A suffix of a ray entering `q` from `p` in direction `d`, with `n` bends left. The
predicate `uses` records points occupied by this ray, not by any of the other rays. -/
private inductive Ray (empty uses : Point → Prop) : Point → Point → ℕ → ℕ → Prop where
  | stop {p q d} (wall : ¬empty q) : Ray empty uses p q d 0
  | pass {p q r d e n} (free : empty q) (hit : uses q) (forward : r ≠ p)
      (step : IsStep q r e) (tail : Ray empty uses q r e n) :
      Ray empty uses p q d (n + if d = e then 0 else 1)

/-- A reversal into a previous interior point repeats it. A reversal at the first point
back to the emitting firefly would enter its dot. -/
private theorem beam_ray {i : HotaruBeamInstance} {F G : Firefly} {B : List Point}
    (h : BeamOK i F G B) (hF : F ∈ i.2.2) (hG : G ∈ i.2.2)
    (hsame : F.1 = G.1 → F = G) (hn : B.dropLast.Nodup) :
    Ray (vacant i) (· ∈ B.dropLast) F.1 (B.getD 0 (0, 0)) F.2.1 (bends (F.1 :: B)) := by
  have aux (l : List Point) (p q : Point) (d : ℕ) (hd : IsStep p q d)
      (hs : p = G.1 → IsStep G.1 q G.2.1) (hc : List.IsChain Adjacent (q :: l))
      (hn : (p :: (q :: l).dropLast).Nodup)
      (hv : ∀ u ∈ (q :: l).dropLast, vacant i u ∧ u ∈ B.dropLast)
      (he : (q :: l).getD l.length (0, 0) = G.1)
      (ha : ¬IsStep G.1 ((p :: q :: l).getD l.length (0, 0)) G.2.1) :
      Ray (vacant i) (· ∈ B.dropLast) p q d (bends (p :: q :: l)) := by
    induction l generalizing p q d with
    | nil =>
      change q = G.1 at he
      exact .stop (fun hq => hq.2.2 G hG he)
    | cons r l ih =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r l)] at hn hv
      obtain ⟨⟨e, _, hqr⟩, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨hp, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨hq, hu⟩ := hv q (by simp)
      have hne : r ≠ p := by
        rintro rfl
        cases l with
        | nil => exact ha (hs he)
        | cons t l => exact hp (by simp)
      rw [bends_cons hd hqr]
      exact .pass hq hu hne hqr (ih q r e hqr (fun h => (hq.2.2 G hG h).elim) hc hn
        (fun u hu => hv u (List.mem_cons_of_mem _ hu)) he ha)
  obtain ⟨hB, hd, hc, hb, hf, he, ha, _⟩ := h
  have hv (u) (hu : u ∈ B.dropLast) : vacant i u := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    rw [List.getElem_dropLast]
    rw [List.length_dropLast] at hj
    refine ⟨(hb _ (List.getElem_mem _)).1, (hb _ (List.getElem_mem _)).2, ?_⟩
    intro H hh
    simpa only [List.getD_eq_getElem B _ (show j < B.length by omega)] using hf j hj H hh
  have hn' := List.nodup_cons.mpr ⟨fun hu => (hv _ hu).2.2 F hF rfl, hn⟩
  cases B with
  | nil => contradiction
  | cons q l =>
    exact aux l F.1 q F.2.1 hd (fun h => hsame h ▸ hd) (List.isChain_cons_cons.mp hc).2
      hn' (fun u hu => ⟨hv u hu, hu⟩) he ha

variable {empty uses : Point → Prop} {p q r : Point} {d e n : ℕ}

private theorem Ray.free (h : Ray empty uses p q d n) (hn : 0 < n) : empty q := by
  cases h with
  | stop => contradiction
  | pass h => exact h

private theorem Ray.advance (h : Ray empty uses p q d n) (hq : empty q) :
    uses q ∧ ∃ r e m, r ≠ p ∧ IsStep q r e ∧ Ray empty uses q r e m ∧
      n = m + if d = e then 0 else 1 := by
  cases h with
  | stop hw => contradiction
  | pass _ hu hf hs ht => exact ⟨hu, _, _, _, hf, hs, ht, rfl⟩

private theorem straight {k : ℕ} (line : ℕ → Point)
    (h : Ray empty uses p (line 0) d 0) (hv : ∀ j ≤ k, empty (line j))
    (hs : ∀ j < k, IsStep (line j) (line (j + 1)) d) : ∀ j ≤ k, uses (line j) := by
  have aux (j : ℕ) (hj : j ≤ k) : ∃ a, Ray empty uses a (line j) d 0 := by
    induction j with
    | zero => exact ⟨p, h⟩
    | succ j ih =>
      obtain ⟨a, hr⟩ := ih (by omega)
      obtain ⟨_, b, e, m, _, hb, ht, he⟩ := hr.advance (hv j (by omega))
      have he' : d = e := by split at he <;> omega
      subst e
      have hb' := hs j hj
      have eq : b = line (j + 1) := by
        simp only [IsStep, Prod.ext_iff] at hb hb'
        ext <;> omega
      rw [← eq, show 0 = m by simp at he; omega]
      exact ⟨_, ht⟩
  intro j hj
  obtain ⟨a, ha⟩ := aux j hj
  exact (ha.advance (hv j hj)).1

/-- The first eastward step leads to the middle of the trunk. Going on east hits a
firefly with one bend still owed. Either of the two remaining directions commits the
beam to the whole corresponding half of the trunk. -/
private theorem half_trunk {x y k : ℕ} (hk : 0 < k) (hy : k ≤ y)
    (h : Ray empty uses (x, y) (x + 1, y) 0 1) (he : ¬empty (x + 2, y))
    (up : ∀ j ≤ k, empty (x + 1, y + j)) (down : ∀ j ≤ k, empty (x + 1, y - j)) :
    (∀ j ≤ k, uses (x + 1, y + j)) ∨ (∀ j ≤ k, uses (x + 1, y - j)) := by
  obtain ⟨h0, ⟨a, b⟩, e, m, hf, hs, ht, hn⟩ := h.advance (up 0 (by omega))
  simp only [IsStep, ne_eq, Prod.ext_iff] at hs hf
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, ha, hb⟩ | ⟨rfl, rfl, hb⟩
  · exact (he (ht.free (by simp at hn; omega))).elim
  · have hm : m = 0 := by simp at hn; omega
    subst m
    left
    rintro (_ | j) hj
    · exact h0
    exact straight (k := k - 1) (fun t => (x + 1, y + (t + 1))) ht
      (fun t h => up _ (by omega)) (fun t _ => Or.inr (Or.inl ⟨rfl, rfl⟩)) j (by omega)
  · omega
  · have hm : m = 0 := by simp at hn; omega
    subst m
    rw [show b = y - (0 + 1) by omega] at ht
    right
    rintro (_ | j) hj
    · exact h0
    exact straight (k := k - 1) (fun t => (x + 1, y - (t + 1))) ht
      (fun t h => down _ (by omega))
      (fun t h => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))) j (by omega)

/-- The horizontal parts after leaving the leg include both the arms and the two straight
passages through each door. Only an arm leads to a contact. -/
private structure Lanes (empty : Point → Prop) where
  bar : Point → Prop
  leg : Point → ℕ → Prop
  side : Point → ℕ → Prop
  contact : Point → Prop
  fromBar : ∀ {p q r e}, IsStep p q 0 → bar q → r ≠ p → IsStep q r e → empty r →
    (e = 0 ∧ bar r) ∨ (e ≠ 0 ∧ leg r e)
  fromLeg : ∀ {p q r d e}, IsStep p q d → leg q d → r ≠ p → IsStep q r e → empty r →
    (d = e ∧ leg r e) ∨ (d ≠ e ∧ side r e)
  fromSide : ∀ {p q r d e}, IsStep p q d → side q d → ¬contact q → r ≠ p → IsStep q r e →
    empty r → d = e ∧ side r e

/-- A four-bend ray cannot turn into a door to avoid visiting a contact. It would still
owe two bends and, until the first of them, be confined to a straight passage. -/
private theorem Lanes.reaches (L : Lanes empty) (h : Ray empty uses p q 0 4)
    (hs : IsStep p q 0) (hb : L.bar q) : ∃ a, uses a ∧ L.contact a := by
  have go {p q d n} (hr : Ray empty uses p q d n) (hs : IsStep p q d)
      (state : (n = 4 ∧ d = 0 ∧ L.bar q) ∨ (n = 3 ∧ L.leg q d) ∨ (n = 2 ∧ L.side q d)) :
      ∃ a, uses a ∧ L.contact a := by
    induction hr with
    | stop => simp at state
    | @pass p q r d e m _ hu hf hqr ht ih =>
      have hv := ht.free (by split_ifs at state <;> rcases state with h | h | h <;> omega)
      by_cases hq : L.contact q
      · exact ⟨q, hu, hq⟩
      apply ih hqr
      rcases state with ⟨hm, rfl, hb⟩ | ⟨hm, hl⟩ | ⟨hm, ha⟩
      · rcases L.fromBar hs hb hf hqr hv with ⟨rfl, h'⟩ | ⟨hne, h'⟩
        · exact Or.inl ⟨by simpa using hm, rfl, h'⟩
        · exact Or.inr (Or.inl ⟨by rw [ite_eq_right (Ne.symm hne)] at hm; omega, h'⟩)
      · rcases L.fromLeg hs hl hf hqr hv with ⟨rfl, h'⟩ | ⟨hne, h'⟩
        · exact Or.inr (Or.inl ⟨by simpa using hm, h'⟩)
        · exact Or.inr (Or.inr ⟨by rw [ite_eq_right hne] at hm; omega, h'⟩)
      · obtain ⟨rfl, h'⟩ := L.fromSide hs ha hq hf hqr hv
        exact Or.inr (Or.inr ⟨by simpa using hm, h'⟩)
  exact go h hs (Or.inl ⟨rfl, rfl, hb⟩)

/-! ### A two-page cell for the incidence matrix

Each group consists of 32 consecutive positions carrying the same Boolean value at even
positions and its complement at odd positions. A clause is a page and a list of positions.
In local coordinates the 18 groups, in order, are
`W a N b g O c e P h d S f T U E i R`. Here `W,R` are the horizontal ports, `N,T` are
the vertical ports, and `P,S` copy `O,T` so a wire can pass across an auxiliary group.
The lower page holds triangles `WaNbOc` and `WePdSf`, the upper one `NgPhEi`.
-/

private abbrev Clause := Bool × List ℕ
private abbrev Signed := List (ℕ × Bool)

private def decodeClause (C : Clause) : Signed :=
  C.2.map fun k => (k / 32, xor C.1 (decide (k % 2 = 1)))

private def holds (z : ℕ → Bool) (cs : List Signed) : Prop :=
  ∀ c ∈ cs, ∃ p ∈ c, z p.1 = p.2

private theorem holds_append (z : ℕ → Bool) (cs ds : List Signed) :
    holds z (cs ++ ds) ↔ holds z cs ∧ holds z ds := List.forall_mem_append

/-- Exactly one of `¬x`, `a`, and `b`: the two sides sum to the corner. -/
private def corner (x a b : ℕ) : List Signed :=
  [[(x, false), (a, true), (b, true)], [(x, true), (a, false)],
    [(x, true), (b, false)], [(a, false), (b, false)]]

private theorem holds_corner (z : ℕ → Bool) (x a b : ℕ) :
    holds z (corner x a b) ↔ (z x).toNat = (z a).toNat + (z b).toNat := by
  simp only [holds, corner, List.mem_cons, List.not_mem_nil, or_false, Prod.exists,
    exists_eq_right', forall_eq_or_imp, Prod.mk.injEq, exists_or, ↓existsAndEq, true_and, forall_eq]
  cases z x <;> cases z a <;> cases z b <;> decide

private def triangle (x a y b z c : ℕ) : List Signed :=
  corner x a c ++ corner y a b ++ corner z b c

private def copyBit (x y : ℕ) : List Signed :=
  [[(x, false), (y, true)], [(x, true), (y, false)]]

private theorem holds_copy (z : ℕ → Bool) (x y : ℕ) :
    holds z (copyBit x y) ↔ z x = z y := by
  simp only [holds, copyBit, List.mem_cons, List.not_mem_nil, or_false, Prod.exists,
    exists_eq_right', forall_eq_or_imp, Prod.mk.injEq, exists_or, ↓existsAndEq, true_and, forall_eq]
  cases z x <;> cases z y <;> decide

private def patch (hit : Bool) : List Signed :=
  triangle 0 1 2 3 5 6 ++ triangle 0 7 8 10 11 12 ++ triangle 2 4 8 9 15 16 ++
    copyBit 5 8 ++ copyBit 11 13 ++ (if hit then copyBit 13 14 else [[(14, false)]]) ++
    corner 17 14 15

/-- Contacts on the two pages, in the same clause order as `patch`. The boundary groups
reserve positions 0 and 3 for incoming wires and 28 and 31 for outgoing wires. -/
private def contacts (hit : Bool) : List Clause :=
  [(false, [12, 39, 205]), (false, [15, 36]), (false, [11, 206]), (false, [40, 202]),
   (false, [70, 45, 103]), (false, [69, 46]), (false, [73, 100]), (false, [42, 104]),
   (false, [166, 109, 199]), (false, [165, 110]), (false, [169, 196]), (false, [106, 200]),
   (false, [6, 231, 397]), (false, [9, 228]), (false, [5, 398]), (false, [232, 394]),
   (false, [262, 237, 327]), (false, [261, 238]), (false, [265, 324]), (false, [234, 328]),
   (false, [358, 333, 391]), (false, [357, 334]), (false, [361, 388]), (false, [330, 392]),
   (true, [77, 134, 524]), (true, [78, 133]), (true, [74, 527]), (true, [137, 523]),
   (true, [273, 140, 294]), (true, [270, 143]), (true, [274, 293]), (true, [139, 297]),
   (true, [493, 300, 518]), (true, [490, 303]), (true, [494, 517]), (true, [299, 521]),
   (true, [171, 268]), (true, [172, 267]), (true, [363, 422]), (true, [364, 421])] ++
   (if hit then [(true, [425, 460]), (true, [426, 459])] else [(true, [459])]) ++
   [(false, [550, 455, 487]), (false, [553, 452]), (false, [549, 488]), (false, [456, 484])]

private theorem contacts_decode (hit : Bool) : (contacts hit).map decodeClause = patch hit := by
  cases hit <;> decide +kernel

private theorem patch_ports (hit : Bool) (z : ℕ → Bool) (hz : holds z (patch hit)) :
    z 13 = z 2 ∧ (z 17).toNat = (z 0).toNat + (hit && z 2).toNat := by
  have ht : holds z (if hit then copyBit 13 14 else [[(14, false)]]) ↔ z 14 = (hit && z 13) := by
    cases hit
    · simp [holds]
    · simp only [↓reduceIte, holds_copy, Bool.true_and]
      exact eq_comm
  simp only [patch, triangle, holds_append, holds_corner, holds_copy, ht] at hz
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := hz
  have hs : z 13 = z 2 := by
    have := (z 2).toNat_le
    have := (z 11).toNat_le
    rw [← h₂]
    apply Bool.eq_iff_iff.mpr
    rw [← Bool.toNat_eq_one, ← Bool.toNat_eq_one]
    rw [h₁] at a
    omega
  refine ⟨hs, ?_⟩
  rw [h₄, h₃, hs, Nat.add_comm, add_left_inj]
  have := (z 0).toNat_le
  have := (z 15).toNat_le
  rw [h₁] at a
  omega

private def assignCell (hit n w r : Bool) (k : ℕ) : Bool :=
  let a := n && w
  let b := n && !w
  let c := w && !n
  let o := xor n w
  [w, a, n, b, b, o, c, c, o, c, b, n, a, n, hit && n, w, a, r].getD k false

private theorem assignCell_holds (hit n w r : Bool)
    (h : r.toNat = w.toNat + (hit && n).toNat) : holds (assignCell hit n w r) (patch hit) := by
  unfold holds
  cases hit <;> cases n <;> cases w <;> cases r <;> first | contradiction | decide +kernel

private abbrev Rows := List (List ℕ)
private abbrev CellValues := ℕ → ℕ → ℕ → Bool

private def marked (rs : Rows) (xs : List ℕ) (i j : ℕ) : Bool :=
  decide (xs.getD j 0 ∈ rs.getD i [])

private def cells (rs : Rows) (xs : List ℕ) (z : CellValues) : Prop :=
  ∀ i < rs.length, ∀ j < xs.length,
    holds (z i j) (patch (marked rs xs i j)) ∧
    (j = 0 → z i j 0 = false) ∧
    (j + 1 < xs.length → z i j 17 = z i (j + 1) 0) ∧
    (j + 1 = xs.length → z i j 17 = true) ∧
    (i + 1 < rs.length → z i j 13 = z (i + 1) j 2)

private def tally (s xs : List ℕ) (W : Finset ℕ) (j : ℕ) :=
  ((xs.take j).filter fun x => decide (x ∈ s) && decide (x ∈ W)).length

private theorem tally_next (s xs : List ℕ) (W : Finset ℕ) {j : ℕ} (hj : j < xs.length) :
    tally s xs W (j + 1) = tally s xs W j +
      (decide (xs.getD j 0 ∈ s) && decide (xs.getD j 0 ∈ W)).toNat := by
  rw [List.getD_eq_getElem _ _ hj]
  unfold tally
  rw [List.take_succ_eq_append_getElem hj, List.filter_append, List.length_append]
  cases h : decide (xs[j] ∈ s) && decide (xs[j] ∈ W) <;> simp [h]

private theorem tally_all (s xs : List ℕ) (W : Finset ℕ)
    (hs : s.Nodup) (hx : xs.Nodup) (h : ∀ x ∈ s, x ∈ xs) :
    tally s xs W xs.length = (s.filter (· ∈ W)).length := by
  rw [tally, List.take_length]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (hx.filter _) (hs.filter _)]
  intro x
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨And.right, fun he => ⟨h x he.1, he⟩⟩

/-- Propagate one bit per column and count the selected columns in each row. The column
list enumerates only names occurring in the input, regardless of the binary universe size. -/
private theorem cells_iff {m : ℕ} {rs : Rows} {xs : List ℕ}
    (hw : ExactHittingSet.WellFormed (m, rs)) (hx : xs.Nodup)
    (hc : ∀ x, x ∈ xs ↔ x ∈ rs.flatten) (hn : 0 < xs.length) :
    (∃ z, cells rs xs z) ↔ ExactHittingSet.ExactHittingSetFeasible (m, rs) := by
  have allRows (W : Finset ℕ) (i : ℕ) (hi : i < rs.length) :
      tally (rs.getD i []) xs W xs.length = (rs[i].filter (· ∈ W)).length := by
    rw [List.getD_eq_getElem _ _ hi]
    exact tally_all _ _ _ (hw _ (List.getElem_mem _)).1 hx fun x h =>
      (hc x).mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, h⟩)
  constructor
  · rintro ⟨z, hz⟩
    let W := xs.toFinset.filter fun x => z 0 (xs.idxOf x) 2
    refine ⟨W, ?_, ?_⟩
    · intro x h
      have hxs : x ∈ xs := List.mem_toFinset.mp (Finset.mem_filter.mp h).1
      obtain ⟨s, hs, h⟩ := List.mem_flatten.mp ((hc x).mp hxs)
      exact (hw _ hs).2 _ h
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    clear hs
    change i < rs.length at hi
    have bits (j : ℕ) (hj : j < xs.length) : z i j 2 = decide (xs.getD j 0 ∈ W) := by
      induction i with
      | zero =>
        rw [List.getD_eq_getElem _ _ hj]
        simp [W, List.getElem_mem, hx.idxOf_getElem j hj]
      | succ i ih =>
        have h := hz i (by omega) j hj
        rw [← h.2.2.2.2 hi, (patch_ports _ _ h.1).1, ih (by omega)]
    have calcStep (j : ℕ) (hj : j < xs.length) :
        (z i j 17).toNat = tally (rs.getD i []) xs W (j + 1) := by
      induction j with
      | zero =>
        have h := hz i hi 0 hj
        rw [(patch_ports _ _ h.1).2, h.2.1 rfl, bits _ hj, tally_next _ _ _ hj]
        rfl
      | succ j ih =>
        have hj' : j < xs.length := by omega
        rw [(patch_ports _ _ (hz i hi _ hj).1).2, ← (hz i hi j hj').2.2.1 hj,
          ih hj', bits _ hj, tally_next _ _ _ hj]
        rfl
    have ht : xs.length - 1 < xs.length := by omega
    have he : xs.length - 1 + 1 = xs.length := by omega
    have h := calcStep _ ht
    rw [(hz i hi _ ht).2.2.2.1 he, he, allRows W i hi] at h
    exact h.symm
  · rintro ⟨W, _, hW⟩
    let t (i j : ℕ) := tally (rs.getD i []) xs W j
    let v (i j : ℕ) := decide (t i j = 1)
    let u (j : ℕ) := decide (xs.getD j 0 ∈ W)
    have last (i : ℕ) (hi : i < rs.length) : t i xs.length = 1 :=
      (allRows W i hi).trans (hW _ (List.getElem_mem _))
    have val (i : ℕ) (hi : i < rs.length) (j : ℕ) : (v i j).toNat = t i j := by
      have h : t i j ≤ t i xs.length := by
        unfold t tally
        rw [List.take_length]
        exact ((List.take_sublist j xs).filter _).length_le
      rw [last i hi] at h
      unfold v
      rcases show t i j = 0 ∨ t i j = 1 by omega with h | h <;> simp [h]
    refine ⟨fun i j => assignCell (marked rs xs i j) (u j) (v i j) (v i (j + 1)), ?_⟩
    intro i hi j hj
    refine ⟨assignCell_holds _ _ _ _ ?_, ?_, fun _ => rfl, ?_, fun _ => rfl⟩
    · rw [val i hi, val i hi]
      exact tally_next _ _ _ hj
    · rintro rfl
      rfl
    · intro he
      change v i (j + 1) = true
      exact decide_eq_true (he.symm ▸ last i hi)

/-! ### Laying out the rows

Read odd rows backwards and interchange the pages there. Each inter-row connection has
two clauses on the page between the rows. Matching the two pairs in reverse order gives
nested, rather than crossing, implications.
-/

private def flipRow (i : ℕ) := decide (i % 2 = 1)

private def slot (n i j k : ℕ) :=
  576 * (n * i + if flipRow i then n - 1 - j else j) + if flipRow i then 575 - k else k

private theorem slot_block {n i j k : ℕ} (hj : j < n) (hk : k < 576) :
    576 * (n * i) ≤ slot n i j k ∧ slot n i j k < 576 * (n * (i + 1)) := by
  rw [slot, Nat.mul_succ]
  split <;> omega

private theorem slot_inj (n : ℕ) : Function.Injective
    (fun p : ℕ × Fin n × Fin 576 => slot n p.1 p.2.1 p.2.2) := by
  rintro ⟨i, j, k⟩ ⟨a, b, c⟩ (h : slot n i j k = slot n a b c)
  have hi := slot_block (i := i) j.isLt k.isLt
  have ha := slot_block (i := a) b.isLt c.isLt
  have eq : i = a := by
    rcases lt_trichotomy i a with hlt | hlt | hlt
    · have : n * (i + 1) ≤ n * a := Nat.mul_le_mul_left _ hlt
      omega
    · exact hlt
    · have : n * (a + 1) ≤ n * i := Nat.mul_le_mul_left _ hlt
      omega
  subst a
  unfold slot at h
  simp only [Prod.mk.injEq, Fin.ext_iff, true_and]
  by_cases ht : flipRow i <;> simp [ht] at h <;> constructor <;> omega

private def lit (v : ℕ → Bool) (C : Clause) := ∃ x ∈ C.2, v x = C.1

private def project (n i j : ℕ) (v : ℕ → Bool) (k : ℕ) : Bool :=
  xor (v (slot n i j k)) (flipRow i)

private def polarity (z : ℕ → Bool) (k : ℕ) : Bool :=
  xor (z (k / 32)) (decide (k % 2 = 1))

private def realize (n i j : ℕ) (C : Clause) : Clause :=
  (xor C.1 (flipRow i), C.2.map (slot n i j))

private def joint (n i j : ℕ) : List Clause :=
  [(flipRow i, [slot n i j 572, slot n i (j + 1) 3]),
   (flipRow i, [slot n i j 575, slot n i (j + 1) 0])]

private def bridge (n i j : ℕ) : List Clause :=
  [(flipRow i, [slot n i j 416, slot n (i + 1) j 64]),
   (flipRow i, [slot n i j 419, slot n (i + 1) j 67])]

private def emitCell (m n i j : ℕ) (hit : Bool) : List Clause :=
  (contacts hit).map (realize n i j) ++
  (if j = 0 then [realize n i j (false, [2])] else []) ++
  (if j + 1 < n then joint n i j else [realize n i j (false, [573])]) ++
  (if i + 1 < m then bridge n i j else [])

private def formula (rs : Rows) (xs : List ℕ) : List Clause :=
  (List.range rs.length).flatMap fun i => (List.range xs.length).flatMap fun j =>
    emitCell rs.length xs.length i j (marked rs xs i j)

private def grouped (m n : ℕ) (v : ℕ → Bool) : Prop :=
  ∀ i < m, ∀ j < n, ∀ k < 575, k % 32 < 31 →
    v (slot n i j k) ≠ v (slot n i j (k + 1))

private theorem lit_slot {n i j : ℕ} {z v : ℕ → Bool}
    (h : ∀ k < 576, project n i j v k = polarity z k) (k : ℕ) (hk : k < 576) (b : Bool) :
    v (slot n i j k) = xor b (flipRow i) ↔ z (k / 32) = xor b (decide (k % 2 = 1)) := by
  have eq := h k hk
  unfold project polarity at eq
  revert eq
  generalize v (slot n i j k) = a, flipRow i = c, z (k / 32) = d, decide (k % 2 = 1) = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem contacts_bound (hit : Bool) : ∀ C ∈ contacts hit, ∀ k ∈ C.2, k < 576 := by
  cases hit <;> decide +kernel

private theorem lit_realize {n i j : ℕ} {z v : ℕ → Bool}
    (h : ∀ k < 576, project n i j v k = polarity z k) (C : Clause)
    (hc : ∀ k ∈ C.2, k < 576) :
    lit v (realize n i j C) ↔ ∃ p ∈ decodeClause C, z p.1 = p.2 := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, List.mem_map_of_mem (f := fun k => (k / 32, xor C.1 (decide (k % 2 = 1)))) hk,
      (lit_slot h k (hc k hk) C.1).mp he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, List.mem_map_of_mem (f := slot n i j) hk, (lit_slot h k (hc k hk) C.1).mpr he⟩

private theorem flip_succ (i : ℕ) : flipRow (i + 1) = !flipRow i := by
  rw [Bool.eq_iff_iff]
  simp only [flipRow, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem lit_joint {n i j : ℕ} {z w v : ℕ → Bool}
    (h : ∀ k < 576, project n i j v k = polarity z k)
    (g : ∀ k < 576, project n i (j + 1) v k = polarity w k) :
    (∀ C ∈ joint n i j, lit v C) ↔ z 17 = w 0 := by
  have a := lit_slot h 572 (by decide) false
  have b := lit_slot h 575 (by decide) false
  have c := lit_slot g 3 (by decide) false
  have d := lit_slot g 0 (by decide) false
  simp only [Bool.false_xor] at a b c d
  simp only [joint, List.mem_cons, List.not_mem_nil, or_false, lit, forall_eq_or_imp,
    exists_eq_or_imp, ↓existsAndEq, true_and, forall_eq]
  rw [a, b, c, d]
  change ((z 17 = false ∨ w 0 = true) ∧ (z 17 = true ∨ w 0 = false)) ↔ _
  cases z 17 <;> cases w 0 <;> decide

private theorem lit_bridge {n i j : ℕ} {z w v : ℕ → Bool}
    (h : ∀ k < 576, project n i j v k = polarity z k)
    (g : ∀ k < 576, project n (i + 1) j v k = polarity w k) :
    (∀ C ∈ bridge n i j, lit v C) ↔ z 13 = w 2 := by
  have a := lit_slot h 416 (by decide) false
  have b := lit_slot h 419 (by decide) false
  have c := lit_slot g 64 (by decide) true
  have d := lit_slot g 67 (by decide) true
  simp only [Bool.false_xor, Bool.true_xor, flip_succ, Bool.not_not] at a b c d
  simp only [bridge, List.mem_cons, List.not_mem_nil, or_false, lit, forall_eq_or_imp,
    exists_eq_or_imp, ↓existsAndEq, true_and, forall_eq]
  rw [a, b, c, d]
  change ((z 13 = false ∨ w 2 = true) ∧ (z 13 = true ∨ w 2 = false)) ↔ _
  cases z 13 <;> cases w 2 <;> decide

private def encodes (m n : ℕ) (v : ℕ → Bool) (z : CellValues) : Prop :=
  ∀ i < m, ∀ j < n, ∀ k < 576, project n i j v k = polarity (z i j) k

private theorem lit_formula {rs : Rows} {xs : List ℕ} {v : ℕ → Bool} {z : CellValues}
    (h : encodes rs.length xs.length v z) : (∀ C ∈ formula rs xs, lit v C) ↔ cells rs xs z := by
  simp only [formula, cells, List.forall_mem_flatMap, List.mem_range]
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j =>
    forall_congr' fun hj => ?_
  have hjk := h i hi j hj
  have localSat : (∀ C ∈ (contacts (marked rs xs i j)).map (realize xs.length i j), lit v C) ↔
      holds (z i j) (patch (marked rs xs i j)) := by
    rw [← contacts_decode, holds, List.forall_mem_map, List.forall_mem_map]
    exact forall_congr' fun C => forall_congr' fun hc => lit_realize hjk C (contacts_bound _ C hc)
  have west : lit v (realize xs.length i j (false, [2])) ↔ z i j 0 = false := by
    rw [lit_realize hjk _ (by decide)]
    simp [decodeClause]
  have east : lit v (realize xs.length i j (false, [573])) ↔ z i j 17 = true := by
    rw [lit_realize hjk _ (by decide)]
    simp [decodeClause]
  simp only [emitCell, List.forall_mem_append, localSat, and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · by_cases h0 : j = 0
    · rw [ite_eq_left h0, List.forall_mem_singleton, west]
      simp [h0]
    simp [h0]
  conv_rhs => rw [← and_assoc]
  refine and_congr ?_ ?_
  · by_cases he : j + 1 < xs.length
    · rw [ite_eq_left he, lit_joint hjk (h i hi _ he)]
      simp [he, Nat.ne_of_lt he]
    · rw [ite_eq_right he, List.forall_mem_singleton, east]
      simp [show j + 1 = xs.length by omega]
  · by_cases hb : i + 1 < rs.length
    · rw [ite_eq_left hb, lit_bridge hjk (h _ hb _ hj)]
      simp [hb]
    simp [hb]

private theorem polarity_next (z : ℕ → Bool) {k : ℕ} (h : k % 32 < 31) :
    polarity z (k + 1) = !polarity z k := by
  have hpar : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := flip_succ k
  unfold polarity
  rw [show (k + 1) / 32 = k / 32 by omega, hpar, Bool.xor_not]

private theorem formula_iff (rs : Rows) (xs : List ℕ) :
    (∃ v, grouped rs.length xs.length v ∧ ∀ C ∈ formula rs xs, lit v C) ↔ ∃ z, cells rs xs z := by
  let n := xs.length
  constructor
  · rintro ⟨v, g, hv⟩
    let z : CellValues := fun i j l => project n i j v (32 * l)
    suffices encodes rs.length xs.length v z from ⟨z, (lit_formula this).mp hv⟩
    intro i hi j hj k hk
    induction k with
    | zero => exact (Bool.xor_false _).symm
    | succ k ih =>
      by_cases ha : k % 32 < 31
      · rw [polarity_next _ ha, ← ih (by omega)]
        unfold project
        rw [Bool.eq_not_of_ne (g i hi j hj k (by omega) ha).symm, Bool.not_xor]
      unfold polarity z
      rw [show 32 * ((k + 1) / 32) = k + 1 by omega, show (k + 1) % 2 = 0 by omega]
      exact (Bool.xor_false _).symm
  · rintro ⟨z, hz⟩
    let s (a : ℕ × Fin n × Fin 576) := slot n a.1 a.2.1 a.2.2
    let assign (a : ℕ × Fin n × Fin 576) :=
      xor (polarity (z a.1 a.2.1) a.2.2) (flipRow a.1)
    let v := Function.extend s assign (fun _ => false)
    have he : encodes rs.length xs.length v z := by
      intro i _ j hj k hk
      have ha := (slot_inj n).extend_apply assign (fun _ => false) (i, ⟨j, hj⟩, ⟨k, hk⟩)
      change v (slot n i j k) = xor (polarity (z i j) k) (flipRow i) at ha
      unfold project
      rw [ha, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    refine ⟨v, ?_, (lit_formula he).mpr hz⟩
    intro i hi j hj k hk ha eq
    have h₁ := he i hi j hj k (by omega)
    have h₂ := he i hi j hj (k + 1) (by omega)
    rw [polarity_next _ ha, ← h₁] at h₂
    unfold project at h₂
    rw [eq] at h₂
    exact Bool.not_ne_self _ h₂.symm

/-! ### Separation of the contacts

For two different clauses on one page, all legs of at least one miss the interval spanned
by the other. Thus if a leg enters another clause's interval, it belongs to a strictly
shorter clause. -/

private abbrev clearSpan (A B : List ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, a ≤ c → c ≤ b → False

private abbrev apart (A B : List ℕ) := clearSpan A B ∨ clearSpan B A

private theorem apart.symm {A B : List ℕ} (h : apart A B) : apart B A := Or.symm h

private theorem contacts_separated (b : Bool) :
    ∀ C ∈ contacts b, ∀ D ∈ contacts b, C.1 = D.1 → C ≠ D → apart C.2 D.2 := by
  cases b <;> decide +kernel

private theorem contacts_gaps (b : Bool) : ∀ C ∈ contacts b,
    (∀ x ∈ C.2, 3 < x ∧ x < 572) ∧
    (C.1 = false → (∀ x ∈ C.2, x < 416) ∨ (∀ x ∈ C.2, 419 < x)) ∧
    (C.1 = true → ∀ x ∈ C.2, 67 < x) := by
  cases b <;> decide +kernel

private theorem slot_cmp {n i j k l : ℕ} (hk : k < 576) (hl : l < 576) :
    slot n i j k ≤ slot n i j l ↔ if flipRow i then l ≤ k else k ≤ l := by
  unfold slot
  split <;> omega

private theorem slot_between {n i j a b u v x : ℕ} (hj : j < n) (hb : b < n)
    (hu : u < 576) (hv : v < 576) (hx : x < 576)
    (h₁ : slot n i j u ≤ slot n a b x) (h₂ : slot n a b x ≤ slot n i j v) :
    i = a ∧ j = b ∧ ((u ≤ x ∧ x ≤ v) ∨ (v ≤ x ∧ x ≤ u)) := by
  have hi := slot_block (i := i) hj hu
  have hi' := slot_block (i := i) hj hv
  have ha := slot_block (i := a) hb hx
  have hia : i = a := by
    rcases lt_trichotomy i a with h | h | h
    · have : n * (i + 1) ≤ n * a := Nat.mul_le_mul_left n h
      omega
    · exact h
    · have : n * (a + 1) ≤ n * i := Nat.mul_le_mul_left n h
      omega
  subst a
  refine ⟨rfl, ?_⟩
  unfold slot at h₁ h₂
  split at h₁ <;> split at h₂ <;> first | contradiction | omega

private theorem clearSpan.map_slot {n i j : ℕ} {A B : List ℕ}
    (ha : ∀ a ∈ A, a < 576) (hb : ∀ b ∈ B, b < 576) (h : clearSpan A B) :
    clearSpan (A.map (slot n i j)) (B.map (slot n i j)) := by
  simp only [clearSpan, List.forall_mem_map]
  intro a h₁ b h₂ c h₃ hac hcb
  rw [slot_cmp (ha _ h₁) (hb _ h₃)] at hac
  rw [slot_cmp (hb _ h₃) (ha _ h₂)] at hcb
  split at hac <;> split at hcb
  · exact h b h₂ a h₁ c h₃ hcb hac
  · contradiction
  · contradiction
  · exact h a h₁ b h₂ c h₃ hac hcb

private theorem inner_apart {n i j a b : ℕ} {t s : Bool} {C D : Clause}
    (hj : j < n) (hb : b < n) (hc : C ∈ contacts t) (hd : D ∈ contacts s)
    (same : i = a → j = b → t = s)
    (hp : (realize n i j C).1 = (realize n a b D).1)
    (hne : realize n i j C ≠ realize n a b D) :
    apart (realize n i j C).2 (realize n a b D).2 := by
  have hC := contacts_bound _ C hc
  have hD := contacts_bound _ D hd
  by_cases he : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := he
    have hts := same rfl rfl
    subst s
    have hpage : C.1 = D.1 := Bool.xor_left_inj.mp hp
    rcases contacts_separated _ _ hc _ hd hpage (fun h => hne (h ▸ rfl)) with h | h
    · exact Or.inl (h.map_slot hC hD)
    · exact Or.inr (h.map_slot hD hC)
  left
  simp only [clearSpan, realize, List.forall_mem_map]
  intro u hu v hv x hx h₁ h₂
  have h := slot_between hj hb (hC _ hu) (hC _ hv) (hD _ hx) h₁ h₂
  exact he ⟨h.1, h.2.1⟩

private def fringe (C : Clause) : Prop :=
  ∃ t : ℕ, C.2 = [576 * t + 2] ∨ C.2 = [576 * t + 573] ∨
    C.2 = (if C.1 then [576 * t + 579, 576 * t + 572] else [576 * t + 572, 576 * t + 579]) ∨
    C.2 = (if C.1 then [576 * t + 576, 576 * t + 575] else [576 * t + 575, 576 * t + 576])

private theorem fringe_joint {n i j : ℕ} (hj : j + 1 < n) {C : Clause}
    (h : C ∈ joint n i j) : fringe C := by
  simp only [joint, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · by_cases hr : flipRow i
    · refine ⟨n * i + (n - 1 - (j + 1)), Or.inr (Or.inr (Or.inl ?_))⟩
      simp [slot, hr]
      omega
    · refine ⟨n * i + j, Or.inr (Or.inr (Or.inl ?_))⟩
      simp [slot, hr]
      omega
  · by_cases hr : flipRow i
    · refine ⟨n * i + (n - 1 - (j + 1)), Or.inr (Or.inr (Or.inr ?_))⟩
      simp [slot, hr]
      omega
    · refine ⟨n * i + j, Or.inr (Or.inr (Or.inr ?_))⟩
      simp [slot, hr]
      omega

private theorem fringe_apart {C D : Clause} (hc : fringe C) (hd : fringe D)
    (hp : C.1 = D.1) (hne : C ≠ D) : apart C.2 D.2 := by
  have ne : C.2 ≠ D.2 := fun h => hne (Prod.ext hp h)
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hd
  rw [hp] at ha
  cases h : D.1 <;> rw [h] at ha hb <;>
    rcases ha with ht | ht | ht | ht <;> rcases hb with hu | hu | hu | hu <;>
    rw [ht, hu] at ne ⊢ <;>
    simp only [↓reduceIte, Bool.false_eq_true, List.cons.injEq, and_true, ne_eq,
      apart, clearSpan, List.forall_mem_singleton, List.forall_mem_cons] at ne ⊢ <;> omega

private def middle (A : List ℕ) := ∀ x ∈ A, 3 < x % 576 ∧ x % 576 < 572

private theorem middle_slot {n i j k : ℕ} (hk : 3 < k ∧ k < 572) :
    3 < slot n i j k % 576 ∧ slot n i j k % 576 < 572 := by
  unfold slot
  split <;> omega

private theorem fringe_middle {C : Clause} {B : List ℕ} (h : fringe C) (hm : middle B) :
    apart C.2 B := by
  have bounds : ∃ t, ∀ u ∈ C.2, 576 * t ≤ u + 4 ∧ u ≤ 576 * t + 3 := by
    obtain ⟨t, ht⟩ := h
    rcases ht with h | h | h | h
    · exact ⟨t, by rw [h, List.forall_mem_singleton]; omega⟩
    all_goals
      refine ⟨t + 1, ?_⟩
      rw [h]
      try split
      all_goals simp only [List.forall_mem_singleton, List.forall_mem_cons]; omega
  obtain ⟨t, ht⟩ := bounds
  left
  intro x hx y hy z hz hxz hzy
  have := ht x hx
  have := ht y hy
  have := hm z hz
  omega

private def link (n i j k : ℕ) : Clause :=
  (flipRow i, [slot n i j (416 + k), slot n (i + 1) j (64 + k)])

private theorem link_inner {n i j a b k : ℕ} {C : Clause} {t : Bool}
    (hj : j < n) (hb : b < n) (hk : k ≤ 3) (hc : C ∈ contacts t)
    (hp : (realize n i j C).1 = (link n a b k).1) :
    apart (realize n i j C).2 (link n a b k).2 := by
  have hg := contacts_gaps _ C hc
  change xor C.1 (flipRow i) = flipRow a at hp
  left
  simp only [clearSpan, realize, List.forall_mem_map, link]
  intro x hx y hy
  rw [List.forall_mem_cons, List.forall_mem_singleton]
  have hC := contacts_bound _ C hc
  constructor
  · intro h₁ h₂
    obtain ⟨rfl, _, hd⟩ := slot_between hj hb (hC _ hx) (hC _ hy)
      (show 416 + k < 576 by omega) h₁ h₂
    have hf : C.1 = false := by cases e : C.1 <;> simp [e] at hp ⊢
    rcases hg.2.1 hf with h | h <;> have := h x hx <;> have := h y hy <;> omega
  · intro h₁ h₂
    obtain ⟨rfl, _, hd⟩ := slot_between hj hb (hC _ hx) (hC _ hy)
      (show 64 + k < 576 by omega) h₁ h₂
    rw [flip_succ] at hp
    have ht : C.1 = true := by cases e : C.1 <;> simp [e] at hp ⊢
    have := hg.2.2 ht x hx
    have := hg.2.2 ht y hy
    omega

private theorem apart_pair {x y a b : ℕ} (h : x < y) (g : a < b)
    (nested : y < a ∨ b < x ∨ (x < a ∧ b < y) ∨ (a < x ∧ y < b)) :
    apart [x, y] [a, b] := by
  simp only [apart, clearSpan, List.forall_mem_singleton, List.forall_mem_cons]
  omega

private theorem link_apart {n i j k a b l : ℕ} (hj : j < n) (hb : b < n)
    (hk : k ≤ 3) (hl : l ≤ 3) (hp : (link n i j k).1 = (link n a b l).1)
    (hd : link n i j k ≠ link n a b l) : apart (link n i j k).2 (link n a b l).2 := by
  have hx := slot_block (i := i) hj (show 416 + k < 576 by omega)
  have hy := slot_block (i := i + 1) hj (show 64 + k < 576 by omega)
  have hu := slot_block (i := a) hb (show 416 + l < 576 by omega)
  have hv := slot_block (i := a + 1) hb (show 64 + l < 576 by omega)
  change flipRow i = flipRow a at hp
  unfold link
  apply apart_pair (lt_of_lt_of_le hx.2 hy.1) (lt_of_lt_of_le hu.2 hv.1)
  by_cases eq : i = a
  · subst a
    have ne : j ≠ b ∨ k ≠ l := by
      by_contra! h
      exact hd (by rw [h.1, h.2])
    clear hx hy hu hv
    right; right
    simp only [slot, flip_succ]
    cases h : flipRow i <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> omega
  unfold flipRow at hp
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at hp
  rcases show i + 1 + 1 ≤ a ∨ a + 1 + 1 ≤ i by omega with h | h
  · exact Or.inl (lt_of_lt_of_le hy.2 ((Nat.mul_le_mul_left 576 (Nat.mul_le_mul_left n h)).trans
      hu.1))
  · exact Or.inr (Or.inl (lt_of_lt_of_le hv.2 ((Nat.mul_le_mul_left 576
      (Nat.mul_le_mul_left n h)).trans hx.1)))

private theorem classify {rs : Rows} {xs : List ℕ} {C : Clause} (hc : C ∈ formula rs xs) :
    fringe C ∨ (∃ i j, j < xs.length ∧ ∃ D ∈ contacts (marked rs xs i j),
      C = realize xs.length i j D) ∨
    (∃ i j k, j < xs.length ∧ k ≤ 3 ∧ C = link xs.length i j k) := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hj
  simp only [emitCell, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
    exact Or.inr (Or.inl ⟨i, j, hj, D, hD, rfl⟩)
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      left
      refine ⟨xs.length * i + if flipRow i then xs.length - 1 - j else j, ?_⟩
      cases e : flipRow i <;> simp [realize, slot, e]
    contradiction
  · split at h
    · exact Or.inl (fringe_joint (by assumption) h)
    obtain rfl := List.mem_singleton.mp h
    left
    refine ⟨xs.length * i + if flipRow i then xs.length - 1 - j else j, ?_⟩
    cases e : flipRow i <;> simp [realize, slot, e]
  · split at h
    · simp only [bridge, List.mem_cons, List.not_mem_nil, or_false] at h
      right; right
      rcases h with rfl | rfl
      · exact ⟨i, j, 0, hj, by decide, rfl⟩
      · exact ⟨i, j, 3, hj, le_rfl, rfl⟩
    contradiction

private theorem fringe_other {rs : Rows} {xs : List ℕ} {C D : Clause} (hc : fringe C)
    (hd : D ∈ formula rs xs) (hp : C.1 = D.1) (hne : C ≠ D) : apart C.2 D.2 := by
  rcases classify hd with h | ⟨i, j, _, A, ha, rfl⟩ | ⟨i, j, k, _, hk, rfl⟩
  · exact fringe_apart hc h hp hne
  · apply fringe_middle hc
    simp only [middle, realize, List.forall_mem_map]
    exact fun x hx => middle_slot ((contacts_gaps _ _ ha).1 _ hx)
  · apply fringe_middle hc
    rw [middle, link]
    simp only [List.forall_mem_singleton, List.forall_mem_cons]
    exact ⟨middle_slot (by omega), middle_slot (by omega)⟩

private theorem separated {rs : Rows} {xs : List ℕ} {C D : Clause}
    (hc : C ∈ formula rs xs) (hd : D ∈ formula rs xs) (hp : C.1 = D.1) (hne : C ≠ D) :
    apart C.2 D.2 := by
  rcases classify hc with h | ⟨i, j, hj, A, ha, rfl⟩ | ⟨i, j, k, hj, hk, rfl⟩
  · exact fringe_other h hd hp hne
  · rcases classify hd with h | ⟨a, b, hb, B, hB, rfl⟩ | ⟨a, b, l, hb, hl, rfl⟩
    · exact (fringe_other h hc hp.symm hne.symm).symm
    · exact inner_apart hj hb ha hB (by rintro rfl rfl; rfl) hp hne
    · exact link_inner hj hb hl ha hp
  · rcases classify hd with h | ⟨a, b, hb, B, hB, rfl⟩ | ⟨a, b, l, hb, hl, rfl⟩
    · exact (fringe_other h hc hp.symm hne.symm).symm
    · exact (link_inner hb hj hk hB hp.symm).symm
    · exact link_apart hj hb hk hl hp hne

/-! ### Separate legs for neighboring copies and occurrences -/

private def countVars (m n : ℕ) := 576 * (n * m)

private theorem slot_lt {n m i j k : ℕ} (hi : i < m) (hj : j < n) (hk : k < 576) :
    slot n i j k < countVars m n :=
  lt_of_lt_of_le (slot_block hj hk).2 (Nat.mul_le_mul_left 576 (Nat.mul_le_mul_left n hi))

private theorem formula_range {rs : Rows} {xs : List ℕ} {C : Clause} (hc : C ∈ formula rs xs) :
    C.2 ≠ [] ∧ ∀ x ∈ C.2, x < countVars rs.length xs.length := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hi hj
  simp only [emitCell, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp h
    have nonempty (s : Bool) : ∀ E ∈ contacts s, E.2 ≠ [] := by cases s <;> decide +kernel
    simp only [realize, ne_eq, List.map_eq_nil_iff, List.forall_mem_map]
    exact ⟨nonempty _ D hD, fun x hx => slot_lt hi hj (contacts_bound _ _ hD _ hx)⟩
  · split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by simp [realize], List.forall_mem_singleton.mpr (slot_lt hi hj (by decide))⟩
    contradiction
  · split at h
    · rename_i hnext
      simp only [joint, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> refine ⟨by simp, ?_⟩ <;>
        rw [List.forall_mem_cons, List.forall_mem_singleton] <;>
        exact ⟨slot_lt hi hj (by decide), slot_lt hi hnext (by decide)⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by simp [realize], List.forall_mem_singleton.mpr (slot_lt hi hj (by decide))⟩
  · split at h
    · rename_i hnext
      simp only [bridge, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> refine ⟨by simp, ?_⟩ <;>
        rw [List.forall_mem_cons, List.forall_mem_singleton] <;>
        exact ⟨slot_lt hi hj (by decide), slot_lt hnext hj (by decide)⟩
    contradiction

private def occurrence (C : Clause) : Clause := (C.1, C.2.map fun x => 4 * x + 1)

private def tie (k : ℕ) (b : Bool) : Clause := (b, [4 * k + 2, 4 * (k + 1)])

private def joins (m n : ℕ) : List Clause :=
  (List.range m).flatMap fun i => (List.range n).flatMap fun j =>
    (List.range 575).flatMap fun k =>
      let x := min (slot n i j k) (slot n i j (k + 1))
      if k % 32 < 31 then [tie x false, tie x true] else []

private def book (rs : Rows) (xs : List ℕ) : List Clause :=
  (formula rs xs).map occurrence ++ joins rs.length xs.length

private def readsLeg (v : ℕ → Bool) (C : Clause) := ∃ k ∈ C.2, v (k / 4) = C.1

private theorem tie_iff {n i j k : ℕ} {v : ℕ → Bool} (hk : k < 575) :
    (∀ C ∈ [tie (min (slot n i j k) (slot n i j (k + 1))) false,
      tie (min (slot n i j k) (slot n i j (k + 1))) true], readsLeg v C) ↔
    v (slot n i j k) ≠ v (slot n i j (k + 1)) := by
  let x := slot n i j k
  let y := slot n i j (k + 1)
  have adj : x + 1 = y ∨ y + 1 = x := by
    dsimp only [x, y, slot]
    split <;> omega
  have hl : (4 * min x y + 2) / 4 = min x y := by omega
  have hr : 4 * (min x y + 1) / 4 = max x y := by omega
  change (∀ C ∈ [tie (min x y) false, tie (min x y) true], readsLeg v C) ↔ v x ≠ v y
  simp only [tie, List.forall_mem_singleton, List.forall_mem_cons]
  simp only [readsLeg, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    hl, ↓existsAndEq, hr, true_and, ne_eq]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    cases v x <;> cases v y <;> decide
  rw [min_eq_right h, max_eq_left h]
  cases v x <;> cases v y <;> decide

private theorem book_iff (rs : Rows) (xs : List ℕ) :
    (∃ v, ∀ C ∈ book rs xs, readsLeg v C) ↔ ∃ z, cells rs xs z := by
  rw [← formula_iff]
  apply exists_congr
  intro v
  rw [book, List.forall_mem_append, List.forall_mem_map, and_comm]
  apply and_congr
  · simp only [joins, List.forall_mem_flatMap, List.mem_range, grouped]
    refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
    split
    · rw [tie_iff hk]
      simp [*]
    simp [*]
  · refine forall_congr' fun C => forall_congr' fun _ => ?_
    simp [readsLeg, occurrence, lit, List.mem_map, show ∀ x : ℕ, (4 * x + 1) / 4 = x by
      intro x; omega]

private def Ordered (n : ℕ) (cs : List Clause) : Prop :=
  (∀ C ∈ cs, C.2 ≠ [] ∧ ∀ k ∈ C.2, k / 4 < n ∧ k % 4 < 3) ∧
  (∀ C ∈ cs, ∀ D ∈ cs, C.1 = D.1 → C ≠ D → apart C.2 D.2)

private theorem joins_mem {m n : ℕ} {C : Clause} (h : C ∈ joins m n) :
    ∃ k, k + 1 < countVars m n ∧ C = tie k C.1 := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hi hj hk
  dsimp only at h
  split at h
  · refine ⟨min (slot n i j k) (slot n i j (k + 1)), ?_, ?_⟩
    · have h₁ := slot_lt hi hj (show k < 576 by omega)
      have h₂ := slot_lt hi hj (show k + 1 < 576 by omega)
      have hne : slot n i j k ≠ slot n i j (k + 1) := by unfold slot; split <;> omega
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
  exact (List.not_mem_nil h).elim

private theorem tie_apart (k : ℕ) (b : Bool) (C : Clause) :
    apart (tie k b).2 (occurrence C).2 := by
  left
  simp only [clearSpan, tie, occurrence, List.forall_mem_map, List.forall_mem_singleton,
    List.forall_mem_cons]
  repeat' constructor
  all_goals intro a _; omega

private theorem ordered_book (rs : Rows) (xs : List ℕ) :
    Ordered (countVars rs.length xs.length) (book rs xs) := by
  constructor
  · intro C hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨A, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨hn, ht⟩ := formula_range ha
      simp only [occurrence, ne_eq, List.map_eq_nil_iff, List.forall_mem_map]
      exact ⟨hn, fun x hx => by have := ht x hx; omega⟩
    · obtain ⟨k, hk, he⟩ := joins_mem h
      rw [he]
      simp only [tie, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and,
        List.forall_mem_singleton, List.forall_mem_cons]
      omega
  intro C hc D hd hp hne
  rcases List.mem_append.mp hc with h | h <;> rcases List.mem_append.mp hd with g | g
  · obtain ⟨A, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp g
    have lift {X Y : List ℕ} (h : clearSpan X Y) :
        clearSpan (X.map fun x => 4 * x + 1) (Y.map fun y => 4 * y + 1) := by
      simp only [clearSpan, List.forall_mem_map]
      exact fun a ha b hb c hc h₁ h₂ => h a ha b hb c hc (by omega) (by omega)
    exact Or.imp lift lift (separated ha hb hp (fun e => hne (e ▸ rfl)))
  · obtain ⟨A, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨k, _, he⟩ := joins_mem g
    rw [he]
    exact (tie_apart _ _ _).symm
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp g
    obtain ⟨k, _, he⟩ := joins_mem h
    rw [he]
    exact tie_apart _ _ _
  · obtain ⟨k, _, he⟩ := joins_mem h
    obtain ⟨l, _, hf⟩ := joins_mem g
    have hkl : k ≠ l := by
      rintro rfl
      exact hne (he.trans ((congrArg (tie k) hp).trans hf.symm))
    rw [he, hf]
    exact apart_pair (by omega) (by omega) (by omega)

/-! ### The coarse grid

A leg is indexed by four times the position plus its lane number (0, 1, or 2).
On either page it drops from its clause's bar, then turns left to the trunk. Increasing
the lane number moves the bend both to the right and towards the spine.
-/

private def lo (C : Clause) := C.2.min?.getD 0
private def hi (C : Clause) := C.2.max?.getD 0
private def level (C : Clause) := 12 + 2 * (hi C - lo C)
private def spine (n : ℕ) := 16 + 8 * n
private def trunkX (j : ℕ) := 10 * j + 2
private def legX (k : ℕ) := 2 * k + 4 + 2 * (k / 4)
private def bendY (k : ℕ) := 6 - 2 * (k % 4)
private def pageY (n : ℕ) (s : Bool) (t : ℕ) := if s then spine n + t else spine n - t
private def port (n : ℕ) (s : Bool) (k : ℕ) : Point :=
  (16 * trunkX (k / 4), 16 * pageY n s (bendY k))
private def source (x y bends : ℕ) : Firefly := ((16 * x - 1, 16 * y), 0, true, bends)
private def bulb (n j : ℕ) := source (trunkX j) (spine n) 1
private def lamp (n : ℕ) (C : Clause) := source (legX (lo C)) (pageY n C.1 (level C)) 4

variable {n : ℕ} {cs : List Clause} {C D : Clause} {k : ℕ}

private theorem Ordered.bounds (o : Ordered n cs) (h : C ∈ cs) :
    lo C ∈ C.2 ∧ hi C ∈ C.2 ∧ ∀ x ∈ C.2, lo C ≤ x ∧ x ≤ hi C := by
  have hn := (o.1 C h).1
  rw [lo, hi, List.min?_eq_some_min hn, List.max?_eq_some_max hn]
  exact ⟨List.min_mem hn, List.max_mem hn, fun _ hx =>
    ⟨List.min_le_of_mem hx, List.le_max_of_mem hx⟩⟩

private theorem Ordered.exclusive (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hp : C.1 = D.1) (hk : k ∈ C.2) (hl : k ∈ D.2) : C = D := by
  by_contra h
  rcases o.2 _ hc _ hd hp h with h | h
  · exact h k hk k hk k hl le_rfl le_rfl
  exact h k hl k hl k hk le_rfl le_rfl

/-- A leg between the extreme legs of another bar lies strictly below that bar
in page coordinates. -/
private theorem Ordered.below (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hp : C.1 = D.1) (hne : C ≠ D) (hk : k ∈ D.2)
    (hx : legX (lo C) ≤ legX k) (hy : legX k ≤ legX (hi C)) : level D + 2 ≤ level C := by
  obtain ⟨hl, hr, _⟩ := o.bounds hc
  obtain ⟨ha, hb, hm⟩ := o.bounds hd
  have h₁ : lo C ≤ k := by unfold legX at hx; omega
  have h₂ : k ≤ hi C := by unfold legX at hy; omega
  rcases o.2 _ hc _ hd hp hne with h | h
  · exact (h _ hl _ hr _ hk h₁ h₂).elim
  have h₅ := hm _ hk
  have h₃ : lo C < lo D := lt_of_not_ge fun he => h _ ha _ hb _ hl he (h₁.trans h₅.2)
  have h₄ : hi D < hi C := lt_of_not_ge fun he => h _ ha _ hb _ hr (h₅.1.trans h₂) he
  unfold level
  omega

private theorem Ordered.level_bound (o : Ordered n cs) (hc : C ∈ cs) :
    12 ≤ level C ∧ level C + 4 ≤ spine n := by
  have := (o.1 _ hc).2 _ (o.bounds hc).2.1
  unfold level spine
  omega

private theorem legX_eq (k : ℕ) : legX k = trunkX (k / 4) + 2 + 2 * (k % 4) := by
  unfold legX trunkX
  omega

/-- Read rays by firefly instead of by list index. The uniqueness of the positions is
needed here because the dot rule refers to the *target* firefly. -/
private theorem rays_of_feasible {I : HotaruBeamInstance} (hw : WellFormed I)
    (sol : HotaruBeamFeasible I) :
    ∃ occupied : Firefly → Point → Prop,
      (∀ x y d, source x y d ∈ I.2.2 → 0 < x →
        Ray (vacant I) (occupied (source x y d)) (16 * x - 1, 16 * y) (16 * x, 16 * y) 0 d) ∧
      (∀ F G p, occupied F p → occupied G p → F = G) := by
  obtain ⟨beam, tgt, ok, disj, _⟩ := sol
  let used (F : Firefly) (p : Point) :=
    ∃ f : Fin I.2.2.length, I.2.2[f] = F ∧ p ∈ (beam f).dropLast
  have loc {f g : Fin I.2.2.length} (h : I.2.2[f].1 = I.2.2[g].1) : f = g := by
    apply Fin.ext
    have hn := hw.2.2.2
    rw [List.nodup_iff_injective_get] at hn
    have e := hn (a₁ := ⟨f.val, by simp⟩) (a₂ := ⟨g.val, by simp⟩) (by simpa using h)
    exact Fin.mk.inj e
  refine ⟨used, ?_, ?_⟩
  · intro x y d hs hx
    obtain ⟨f, he⟩ := List.mem_iff_get.mp hs
    change I.2.2[f] = source x y d at he
    have hu : used (source x y d) = (· ∈ (beam f).dropLast) := by
      funext p
      apply propext
      constructor
      · rintro ⟨g, hg, hm⟩
        have hfg := loc (congrArg Prod.fst (hg.trans he.symm))
        exact hfg ▸ hm
      exact fun h => ⟨f, he, h⟩
    rw [hu]
    have hn : (beam f).dropLast.Nodup := by
      rw [List.nodup_iff_injective_get]
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      rw [List.length_dropLast] at ha hb
      refine Fin.ext (disj f f a ha b hb ?_).2
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simpa only [List.get_eq_getElem, List.getElem_dropLast] using h
    have hr := beam_ray (ok f) (List.getElem_mem _) (List.getElem_mem _)
      (fun h => congrArg (fun j : Fin I.2.2.length => I.2.2[j]) (loc h)) hn
    have hdir := (ok f).2.1
    have hnum := (ok f).2.2.2.2.2.2.2
    rw [he] at hr hdir hnum
    rw [hnum rfl] at hr
    simp only [source, IsStep, Prod.ext_iff] at hdir
    have hpt : (beam f).getD 0 (0, 0) = (16 * x, 16 * y) := by ext <;> omega
    rw [hpt] at hr
    exact hr
  · rintro F G p ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    obtain ⟨a, ha, h₁⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨b, hb, h₂⟩ := List.mem_iff_getElem.mp hg
    rw [List.getElem_dropLast] at h₁ h₂
    rw [List.length_dropLast] at ha hb
    have he : f = g := (disj f g a ha b hb (by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact h₁.trans h₂.symm)).1
    rw [he]

private theorem trunk_bit {x y : ℕ} (hx : 0 < x) (hy : 112 ≤ y)
    (h : Ray empty uses (x - 1, y) (x, y) 0 1) (he : ¬empty (x + 1, y))
    (hv : ∀ t ≤ 112, empty (x, y + t) ∧ empty (x, y - t)) :
    (∀ t ≤ 112, uses (x, y + t)) ∨ (∀ t ≤ 112, uses (x, y - t)) := by
  cases x with
  | zero => contradiction
  | succ x =>
    exact half_trunk (x := x) (k := 112) (by decide) hy h he (fun t ht => (hv t ht).1)
      (fun t ht => (hv t ht).2)

private theorem port_blocked {j : ℕ} {s : Bool}
    (hor : (∀ t ≤ 112, uses (16 * trunkX j, 16 * spine n + t)) ∨
      (∀ t ≤ 112, uses (16 * trunkX j, 16 * spine n - t)))
    (hs : (∀ t ≤ 112, uses (16 * trunkX j, 16 * spine n + t)) ↔ s = true)
    (hk : k / 4 = j) : uses (port n s k) := by
  have hlim : 16 * bendY k ≤ 112 := by unfold bendY; omega
  unfold port
  rw [hk]
  cases s with
  | true =>
    simp only [pageY, ↓reduceIte, Nat.mul_add]
    exact hs.mpr rfl _ hlim
  | false =>
    simp only [pageY, Bool.false_eq_true, ↓reduceIte, Nat.mul_sub]
    exact hor.resolve_left (fun h => Bool.false_ne_true (hs.mp h)) _ hlim

/-- Once the local lanes have been checked, disjointness reads off a satisfying assignment:
the blocked page at a trunk is the negation of the bit for that position. -/
private theorem read_ports {I : HotaruBeamInstance} (o : Ordered n cs) (hw : WellFormed I)
    (trunks : ∀ j < n, bulb n j ∈ I.2.2 ∧
      ¬vacant I (16 * trunkX j + 1, 16 * spine n) ∧
      ∀ t ≤ 112, vacant I (16 * trunkX j, 16 * spine n + t) ∧
        vacant I (16 * trunkX j, 16 * spine n - t))
    (bars : ∀ C ∈ cs, lamp n C ∈ I.2.2 ∧ ∃ L : Lanes (vacant I),
      L.bar (16 * legX (lo C), 16 * pageY n C.1 (level C)) ∧
      ∀ p, L.contact p → ∃ k ∈ C.2, p = port n C.1 k)
    (sol : HotaruBeamFeasible I) : ∃ v, ∀ C ∈ cs, readsLeg v C := by
  classical
  obtain ⟨occ, hocc, disj⟩ := rays_of_feasible hw sol
  let up (j : ℕ) := ∀ t ≤ 112, occ (bulb n j) (16 * trunkX j, 16 * spine n + t)
  have bit (j : ℕ) : ∃ b : Bool, ∀ s : Bool, b ≠ s → (up j ↔ s = true) := by
    by_cases h : up j
    · exact ⟨false, by rintro (_ | _) hn <;> first | contradiction | simp [h]⟩
    · exact ⟨true, by rintro (_ | _) hn <;> first | contradiction | simp [h]⟩
  choose v hvbit using bit
  have block (j : ℕ) (hj : j < n) (s : Bool) (hs : v j ≠ s) (k : ℕ) (hk : k / 4 = j) :
      occ (bulb n j) (port n s k) := by
    obtain ⟨hb, he, hv⟩ := trunks j hj
    have hpos : 0 < trunkX j := by unfold trunkX; omega
    have h := hocc (trunkX j) (spine n) 1 hb hpos
    have hor := trunk_bit (x := 16 * trunkX j) (y := 16 * spine n)
      (by omega) (by unfold spine; omega) h he hv
    refine port_blocked (n := n) (s := s) (j := j) (k := k) (uses := occ (bulb n j)) hor ?_ hk
    exact hvbit j s hs
  refine ⟨v, fun C hC => ?_⟩
  obtain ⟨hl, L, hbar, hc⟩ := bars _ hC
  have hp : 0 < legX (lo C) := by unfold legX; omega
  have hr := hocc (legX (lo C)) (pageY n C.1 (level C)) 4 hl hp
  have hstep : IsStep (16 * legX (lo C) - 1, 16 * pageY n C.1 (level C))
      (16 * legX (lo C), 16 * pageY n C.1 (level C)) 0 := by
    exact Or.inl ⟨rfl, Prod.ext (by dsimp; omega) rfl⟩
  obtain ⟨p, hu, hand⟩ := L.reaches hr hstep hbar
  obtain ⟨k, hk, rfl⟩ := hc _ hand
  refine ⟨k, hk, ?_⟩
  by_contra hne
  have he := disj (lamp n C) (bulb n (k / 4)) (port n C.1 k) hu
    (block (k / 4) ((o.1 _ hC).2 _ hk).1 C.1 hne k rfl)
  have he' : (4 : ℕ) = 1 := congrArg (fun F : Firefly => F.2.2.2) he
  contradiction

private abbrev Box := Point × Point

private def onLine (L : Box) (p : Point) : Prop :=
  16 * L.1.1 ≤ p.1 ∧ p.1 ≤ 16 * L.2.1 ∧ 16 * L.1.2 ≤ p.2 ∧ p.2 ≤ 16 * L.2.2

private def pole (n j : ℕ) : Box :=
  ((trunkX j, spine n - 7), (trunkX j, spine n + 7))

private def bar (n : ℕ) (C : Clause) : Box :=
  ((legX (lo C), pageY n C.1 (level C)), (legX (hi C), pageY n C.1 (level C)))

private def arm (n : ℕ) (C : Clause) (k : ℕ) : Box :=
  ((trunkX (k / 4), pageY n C.1 (bendY k)), (legX k, pageY n C.1 (bendY k)))

private def leg (n : ℕ) (C : Clause) (k : ℕ) : Box :=
  let b := pageY n C.1 (bendY k)
  let a := pageY n C.1 (level C)
  ((legX k, min a b), (legX k, max a b))

private def lines (n : ℕ) (cs : List Clause) (L : Box) : Prop :=
  (∃ j < n, L = pole n j) ∨ ∃ C ∈ cs, L = bar n C ∨ ∃ k ∈ C.2, L = leg n C k ∨ L = arm n C k

private def socket (n : ℕ) (C : Clause) (k : ℕ) : Point :=
  (16 * legX k, 16 * pageY n C.1 (level C))

private def elbow (n : ℕ) (C : Clause) (k : ℕ) : Point :=
  (16 * legX k, 16 * pageY n C.1 (bendY k))

private theorem on_bar {p : Point} : onLine (bar n C) p ↔
    16 * legX (lo C) ≤ p.1 ∧ p.1 ≤ 16 * legX (hi C) ∧ p.2 = 16 * pageY n C.1 (level C) := by
  simp only [onLine, bar]
  omega

private theorem on_arm {p : Point} : onLine (arm n C k) p ↔
    16 * trunkX (k / 4) ≤ p.1 ∧ p.1 ≤ 16 * legX k ∧ p.2 = 16 * pageY n C.1 (bendY k) := by
  simp only [onLine, arm]
  omega

private theorem on_leg {p : Point} : onLine (leg n C k) p ↔
    p.1 = 16 * legX k ∧
    16 * min (pageY n C.1 (level C)) (pageY n C.1 (bendY k)) ≤ p.2 ∧
    p.2 ≤ 16 * max (pageY n C.1 (level C)) (pageY n C.1 (bendY k)) := by
  simp only [onLine, leg]
  omega

private theorem bend_bounds (k : ℕ) (hk : k % 4 < 3) : 2 ≤ bendY k ∧ bendY k ≤ 6 := by
  unfold bendY
  omega

private theorem same_page {s t : Bool} {y z : ℕ} (h : 0 < y) (g : 0 < z)
    (he : pageY n s y = pageY n t z) : s = t := by
  have : 0 < spine n := by unfold spine; omega
  cases s <;> cases t <;> simp [pageY] at he ⊢ <;> omega

private theorem pageY_inj {s : Bool} {y z : ℕ} (h : y ≤ spine n) (g : z ≤ spine n)
    (he : pageY n s y = pageY n s z) : y = z := by
  unfold pageY at he
  split at he <;> omega

private theorem Ordered.bar_pole (o : Ordered n cs) (hc : C ∈ cs) {p : Point}
    (h : onLine (bar n C) p) (j : ℕ) : ¬onLine (pole n j) p := by
  have hy := (on_bar.mp h).2.2
  have := o.level_bound hc
  unfold pageY at hy
  simp only [onLine, pole]
  split at hy <;> omega

private theorem Ordered.bar_arm (o : Ordered n cs) (hc : C ∈ cs) {p : Point}
    (h : onLine (bar n C) p) (D : Clause) (l : ℕ) : ¬onLine (arm n D l) p := by
  intro ha
  have hy := (on_bar.mp h).2.2
  have hz := (on_arm.mp ha).2.2
  have := o.level_bound hc
  unfold pageY at hy hz
  unfold bendY at hz
  split at hy <;> split at hz <;> omega

private theorem Ordered.bar_bar (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs) {p : Point}
    (h : onLine (bar n C) p) (g : onLine (bar n D) p) : C = D := by
  obtain ⟨ha, hb, hy⟩ := on_bar.mp h
  obtain ⟨hu, hv, hz⟩ := on_bar.mp g
  have ht := o.level_bound hc
  have ht' := o.level_bound hd
  have he : pageY n C.1 (level C) = pageY n D.1 (level D) := by omega
  have hp := same_page (by omega) (by omega) he
  rw [hp] at he
  have he' := pageY_inj (by omega) (by omega) he
  by_contra hne
  rcases le_total (legX (lo C)) (legX (lo D)) with h₁ | h₁
  · have := o.below hc hd hp hne (o.bounds hd).1 h₁ (by omega)
    omega
  have := o.below hd hc hp.symm (Ne.symm hne) (o.bounds hc).1 h₁ (by omega)
  omega

private theorem Ordered.bar_leg (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ D.2) {p : Point} (h : onLine (bar n C) p) (g : onLine (leg n D k) p) :
    C = D ∧ p = socket n C k := by
  obtain ⟨ha, hb, hy⟩ := on_bar.mp h
  obtain ⟨hx, hz⟩ := on_leg.mp g
  have ht := o.level_bound hc
  have ht' := o.level_bound hd
  have hk' := bend_bounds k ((o.1 _ hd).2 _ hk).2
  have hp : C.1 = D.1 ∧ level C ≤ level D := by
    unfold pageY at hy hz
    cases h₁ : C.1 <;> cases h₂ : D.1 <;> simp [h₁, h₂] at hy hz ⊢ <;> omega
  refine ⟨?_, Prod.ext hx hy⟩
  by_contra hne
  have := o.below hc hd hp.1 hne hk (by omega) (by omega)
  omega

private theorem Ordered.leg_pole (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2) {p : Point}
    (h : onLine (leg n C k) p) (j : ℕ) : ¬onLine (pole n j) p := by
  have hx := (on_leg.mp h).1
  have := (o.1 _ hc).2 _ hk
  simp only [onLine, pole, trunkX]
  unfold legX at hx
  omega

private theorem Ordered.leg_leg (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) {p : Point}
    (h : onLine (leg n C k) p) (g : onLine (leg n D l) p) : C = D ∧ k = l := by
  obtain ⟨hx, hy⟩ := on_leg.mp h
  obtain ⟨hu, hv⟩ := on_leg.mp g
  have hkl : k = l := by unfold legX at hx hu; omega
  subst l
  refine ⟨o.exclusive hc hd ?_ hk hl, rfl⟩
  have := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have := o.level_bound hc
  have := o.level_bound hd
  unfold pageY at hy hv
  cases h₁ : C.1 <;> cases h₂ : D.1 <;> simp [h₁, h₂] at hy hv ⊢ <;> omega

private theorem Ordered.leg_arm (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) {p : Point}
    (h : onLine (leg n C k) p) (g : onLine (arm n D l) p) :
    C = D ∧ k = l ∧ p = elbow n C k := by
  obtain ⟨hx, hy⟩ := on_leg.mp h
  obtain ⟨hu, hv, hz⟩ := on_arm.mp g
  have hk' := (o.1 _ hc).2 _ hk
  have hl' := (o.1 _ hd).2 _ hl
  have hb := bend_bounds k hk'.2
  have hb' := bend_bounds l hl'.2
  have ht := o.level_bound hc
  have hp : C.1 = D.1 ∧ bendY k ≤ bendY l := by
    unfold pageY at hy hz
    cases h₁ : C.1 <;> cases h₂ : D.1 <;> simp [h₁, h₂] at hy hz ⊢ <;> omega
  have hkl : k = l := by
    have hle := hp.2
    unfold bendY at hle
    unfold legX at hx hv
    unfold trunkX at hu
    omega
  subst l
  rw [← hp.1] at hz
  exact ⟨o.exclusive hc hd hp.1 hk hl, rfl, Prod.ext hx hz⟩

private theorem Ordered.arm_pole (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2) {p : Point}
    {j : ℕ} (h : onLine (arm n C k) p) (g : onLine (pole n j) p) :
    j = k / 4 ∧ p = port n C.1 k := by
  obtain ⟨hx, hy, hz⟩ := on_arm.mp h
  simp only [onLine, pole] at g
  have hj : j = k / 4 := by
    have := (o.1 _ hc).2 _ hk
    unfold legX at hy
    unfold trunkX at hx g
    omega
  subst j
  exact ⟨rfl, Prod.ext (show p.1 = 16 * trunkX (k / 4) by omega) hz⟩

private theorem Ordered.arm_arm (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) {p : Point}
    (h : onLine (arm n C k) p) (g : onLine (arm n D l) p) : C = D ∧ k = l := by
  obtain ⟨hx, hy, hz⟩ := on_arm.mp h
  obtain ⟨hu, hv, hw⟩ := on_arm.mp g
  have hk' := (o.1 _ hc).2 _ hk
  have hl' := (o.1 _ hd).2 _ hl
  have hb := bend_bounds k hk'.2
  have hb' := bend_bounds l hl'.2
  have hs : 16 ≤ spine n := by unfold spine; omega
  have he : pageY n C.1 (bendY k) = pageY n D.1 (bendY l) := by omega
  have hp := same_page (by omega) (by omega) he
  rw [hp] at he
  have he' := pageY_inj (by omega) (by omega) he
  have hkl : k = l := by
    unfold trunkX at hx hu
    unfold legX at hy hv
    unfold bendY at he'
    omega
  subst l
  exact ⟨o.exclusive hc hd hp hk hl, rfl⟩

/-- Adjacent grid points on two scaled lines must stay on the first or pass through an
intersection on the second. Two consecutive integers cannot both be grid multiples. -/
private theorem onLine.near {A B : Box} {q r : Point} (h : onLine A q) (g : onLine B r)
    (hs : IsStep q r e) : onLine A r ∨ onLine B q := by
  unfold onLine at *
  simp only [IsStep, Prod.ext_iff] at hs
  rcases hs with hs | hs | hs | hs <;> omega

private def rail (n : ℕ) (cs : List Clause) (p : Point) := ∃ L, lines n cs L ∧ onLine L p

private theorem rail.grid {p : Point} (h : rail n cs p) : p.1 % 16 = 0 ∨ p.2 % 16 = 0 := by
  obtain ⟨L, hL, hp⟩ := h
  rcases hL with ⟨j, _, rfl⟩ | ⟨C, _, rfl | ⟨k, _, rfl | rfl⟩⟩
  · simp only [onLine, pole] at hp
    omega
  · have := on_bar.mp hp
    omega
  · have := on_leg.mp hp
    omega
  have := on_arm.mp hp
  omega

/-- Horizontal door passages have two possible offsets. Beyond the vertical line their
interiors have width three. The fourth step lands on a ring. -/
private def acrossX (p : Point) :=
  (p.2 % 16 = 6 ∨ p.2 % 16 = 10) ∧ (p.1 % 16 ≤ 3 ∨ 13 ≤ p.1 % 16)

private def acrossY (n : ℕ) (cs : List Clause) (p : Point) :=
  ∃ x y : ℕ, (p.1 = 16 * x + 6 ∨ p.1 = 16 * x + 10) ∧
    16 * y ≤ p.2 + 3 ∧ p.2 ≤ 16 * y + 3 ∧ ¬rail n cs (16 * x + 8, 16 * y)

private def possible (n : ℕ) (cs : List Clause) (p : Point) : Prop :=
  rail n cs p ∨ acrossX p ∨ acrossY n cs p

private def throughDoor (p : Point) (d : ℕ) :=
  (p.2 % 16 = 6 ∨ p.2 % 16 = 10) ∧
  ((d = 0 ∧ 0 < p.1 % 16 ∧ p.1 % 16 ≤ 3) ∨ (d = 2 ∧ 13 ≤ p.1 % 16))

private theorem throughDoor.next (h : throughDoor q d) (hp : IsStep p q d)
    (hf : r ≠ p) (hs : IsStep q r e) (hr : possible n cs r) : d = e ∧ throughDoor r e := by
  have hem : r.1 % 16 = 0 ∨ r.2 % 16 = 0 ∨ acrossX r ∨ r.1 % 16 = 6 ∨ r.1 % 16 = 10 := by
    rcases hr with h | h | ⟨x, _, h, _⟩
    · exact Or.imp_right Or.inl h.grid
    · exact Or.inr (Or.inr (Or.inl h))
    omega
  simp only [IsStep, ne_eq, Prod.ext_iff] at hp hf hs
  unfold acrossX at hem
  unfold throughDoor at h ⊢
  rcases hs with hs | hs | hs | hs <;> omega

private theorem horizontal_next {L : Box} (hl : lines n cs L) (hh : L.1.2 = L.2.2)
    (h : onLine L q) (hs : IsStep q r e) (hr : possible n cs r) : rail n cs r := by
  rcases hr with hr | hr | ⟨x, y, hx, hy, hy', hw⟩
  · exact hr
  · unfold acrossX at hr
    unfold onLine at h
    simp only [IsStep, Prod.ext_iff] at hs
    omega
  exfalso
  apply hw
  refine ⟨L, hl, ?_⟩
  simp only [onLine] at h ⊢
  simp only [IsStep, Prod.ext_iff] at hs
  omega

private theorem move_horizontal (hp : IsStep p q 0) (hf : r ≠ p)
    (hs : IsStep q r e) (hr : r.2 = q.2) : e = 0 := by
  simp only [IsStep, ne_eq, Prod.ext_iff] at hp hf hs
  omega

private theorem move_left (hp : IsStep p q 2) (hf : r ≠ p)
    (hs : IsStep q r e) (hr : r.2 = q.2) : e = 2 := by
  simp only [IsStep, ne_eq, Prod.ext_iff] at hp hf hs
  omega

private def towards (b : Bool) := if b then 3 else 1

private def descending (n : ℕ) (C : Clause) (p : Point) (d : ℕ) : Prop :=
  d = towards C.1 ∧ ∃ k ∈ C.2, onLine (leg n C k) p ∧ p ≠ socket n C k

private def lateral (n : ℕ) (C : Clause) (p : Point) (d : ℕ) : Prop :=
  throughDoor p d ∨ d = 2 ∧ ∃ k ∈ C.2, onLine (arm n C k) p ∧ p ≠ elbow n C k

private theorem Ordered.from_bar (o : Ordered n cs) (hc : C ∈ cs)
    (hp : IsStep p q 0) (h : onLine (bar n C) q) (hf : r ≠ p)
    (hs : IsStep q r e) (hr : possible n cs r) :
    (e = 0 ∧ onLine (bar n C) r) ∨ (e ≠ 0 ∧ descending n C r e) := by
  obtain ⟨L, hl, hg⟩ := horizontal_next (L := bar n C) (Or.inr ⟨C, hc, Or.inl rfl⟩) rfl h hs hr
  have go (ha : onLine (bar n C) r) : e = 0 ∧ onLine (bar n C) r :=
    ⟨move_horizontal hp hf hs ((on_bar.mp ha).2.2.trans (on_bar.mp h).2.2.symm), ha⟩
  rcases h.near hg hs with ha | ha
  · exact Or.inl (go ha)
  rcases hl with ⟨j, _, rfl⟩ | ⟨D, hd, rfl | ⟨k, hk, rfl | rfl⟩⟩
  · exact (o.bar_pole hc h j ha).elim
  · obtain rfl := o.bar_bar hc hd h ha
    exact Or.inl (go hg)
  · obtain ⟨rfl, rfl⟩ := o.bar_leg hc hd hk h ha
    right
    have ht := o.level_bound hc
    have hk' := bend_bounds k ((o.1 _ hc).2 _ hk).2
    have hx := on_leg.mp hg
    refine ⟨?_, ?_, k, hk, hg, ?_⟩ <;>
      simp only [socket, IsStep, ne_eq, Prod.ext_iff, towards] at hs ⊢ <;>
      cases he : C.1 <;> simp [pageY, he] at hx hs ⊢ <;> omega
  exact (o.bar_arm hc h D k ha).elim

private theorem Ordered.from_leg (o : Ordered n cs) (hc : C ∈ cs)
    (hp : IsStep p q d) (h : descending n C q d) (hf : r ≠ p)
    (hs : IsStep q r e) (hr : possible n cs r) :
    (d = e ∧ descending n C r e) ∨ (d ≠ e ∧ lateral n C r e) := by
  obtain ⟨rfl, k, hk, h, hq⟩ := h
  have h₁ := on_leg.mp h
  have go (ha : onLine (leg n C k) r) : towards C.1 = e ∧ descending n C r e := by
    have h₂ := on_leg.mp ha
    have he : towards C.1 = e := by
      simp only [towards, IsStep, ne_eq, Prod.ext_iff] at hp hs hf ⊢
      split at hp <;> split <;> first | contradiction | omega
    refine ⟨he, he.symm, k, hk, ha, ?_⟩
    intro heq
    rw [← he, heq] at hs
    have ht := o.level_bound hc
    have hk' := bend_bounds k ((o.1 _ hc).2 _ hk).2
    cases a : C.1 <;> simp [socket, IsStep, towards, pageY, a] at hs h₁ <;> omega
  rcases hr with ⟨L, hl, hg⟩ | hx | ⟨x, y, hx, _⟩
  · rcases h.near hg hs with ha | ha
    · exact Or.inl (go ha)
    rcases hl with ⟨j, _, rfl⟩ | ⟨D, hd, rfl | ⟨l, hl, rfl | rfl⟩⟩
    · exact (o.leg_pole hc hk h j ha).elim
    · obtain ⟨rfl, he⟩ := o.bar_leg hd hc hk ha h
      exact (hq he).elim
    · obtain ⟨rfl, rfl⟩ := o.leg_leg hc hd hk hl h ha
      exact Or.inl (go hg)
    · obtain ⟨rfl, rfl, rfl⟩ := o.leg_arm hc hd hk hl h ha
      have h₂ := on_arm.mp hg
      have hleft : e = 2 ∧ r ≠ elbow n C k := by
        simp only [IsStep, elbow, ne_eq, Prod.ext_iff] at hs ⊢
        omega
      exact Or.inr ⟨by unfold towards; split <;> omega, Or.inr ⟨hleft.1, k, hk, hg, hleft.2⟩⟩
  · by_cases hv : r.1 = q.1
    · have hb := o.level_bound hc
      have ha := bend_bounds k ((o.1 _ hc).2 _ hk).2
      apply Or.inl
      apply go
      rw [on_leg]
      simp only [IsStep, Prod.ext_iff] at hs
      unfold acrossX at hx
      omega
    · right
      have hh : e = 0 ∨ e = 2 := by simp only [IsStep, Prod.ext_iff] at hs; omega
      refine ⟨by unfold towards; split <;> omega, Or.inl ?_⟩
      unfold throughDoor
      simp only [IsStep, Prod.ext_iff] at hs
      exact ⟨hx.1, by omega⟩
  · simp only [IsStep, Prod.ext_iff] at hs
    omega

private theorem Ordered.from_side (o : Ordered n cs) (hc : C ∈ cs)
    (hp : IsStep p q d) (h : lateral n C q d) (hn : ¬∃ k ∈ C.2, q = port n C.1 k)
    (hf : r ≠ p) (hs : IsStep q r e) (hr : possible n cs r) : d = e ∧ lateral n C r e := by
  rcases h with h | ⟨rfl, k, hk, h, hq⟩
  · obtain ⟨rfl, h'⟩ := h.next hp hf hs hr
    exact ⟨rfl, Or.inl h'⟩
  obtain ⟨L, hl, hg⟩ := horizontal_next (L := arm n C k)
    (Or.inr ⟨C, hc, Or.inr ⟨k, hk, Or.inr rfl⟩⟩) rfl h hs hr
  have stay : onLine (arm n C k) r := by
    rcases h.near hg hs with ha | ha
    · exact ha
    rcases hl with ⟨j, _, rfl⟩ | ⟨D, hd, rfl | ⟨l, hl, rfl | rfl⟩⟩
    · exact (hn ⟨k, hk, (o.arm_pole hc hk h ha).2⟩).elim
    · exact (o.bar_arm hd ha C k h).elim
    · obtain ⟨rfl, rfl, he⟩ := o.leg_arm hd hc hl hk ha h
      exact (hq he).elim
    · obtain ⟨rfl, rfl⟩ := o.arm_arm hc hd hk hl h ha
      exact hg
  have a := on_arm.mp h
  have b := on_arm.mp stay
  have he := move_left hp hf hs (b.2.2.trans a.2.2.symm)
  subst e
  refine ⟨rfl, Or.inr ⟨rfl, k, hk, stay, ?_⟩⟩
  simp only [IsStep, elbow, ne_eq, Prod.ext_iff] at hs ⊢
  omega

private def Ordered.lanes (o : Ordered n cs) (hc : C ∈ cs)
    (allowed : ∀ p, empty p → possible n cs p) : Lanes empty where
  bar := onLine (bar n C)
  leg := descending n C
  side := lateral n C
  contact p := ∃ k ∈ C.2, p = port n C.1 k
  fromBar hp h hf hs hr := o.from_bar hc hp h hf hs (allowed _ hr)
  fromLeg hp h hf hs hr := o.from_leg hc hp h hf hs (allowed _ hr)
  fromSide hp h hn hf hs hr := o.from_side hc hp h hn hf hs (allowed _ hr)

private theorem Ordered.no_east (o : Ordered n cs) (j : ℕ) :
    ¬possible n cs (16 * trunkX j + 1, 16 * spine n) := by
  rintro (⟨L, hl, h⟩ | h | ⟨x, y, hx, _⟩)
  · rcases hl with ⟨a, _, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
    · simp only [onLine, pole] at h
      omega
    · have := o.level_bound hc
      have he := on_bar.mp h
      simp only [pageY] at he
      split at he <;> omega
    · have := on_leg.mp h
      omega
    · have := bend_bounds k ((o.1 _ hc).2 _ hk).2
      have hs : 16 ≤ spine n := by unfold spine; omega
      have he := on_arm.mp h
      simp only [pageY] at he
      split at he <;> omega
  · unfold acrossX at h
    omega
  · omega

private theorem Ordered.sound {I : HotaruBeamInstance} (o : Ordered n cs) (hw : WellFormed I)
    (hp : ∀ p, vacant I p → possible n cs p) (hrail : ∀ p, rail n cs p → vacant I p)
    (hb : ∀ j < n, bulb n j ∈ I.2.2) (hl : ∀ C ∈ cs, lamp n C ∈ I.2.2)
    (h : HotaruBeamFeasible I) : ∃ v, ∀ C ∈ cs, readsLeg v C := by
  refine read_ports o hw ?_ ?_ h
  · intro j hj
    refine ⟨hb j hj, fun he => o.no_east j (hp _ he), ?_⟩
    intro t ht
    have hs : 16 ≤ spine n := by unfold spine; omega
    have hL : lines n cs (pole n j) := Or.inl ⟨j, hj, rfl⟩
    constructor <;> apply hrail <;> refine ⟨_, hL, ?_⟩ <;> simp only [onLine, pole] <;> omega
  · intro C hc
    refine ⟨hl _ hc, o.lanes hc hp, ?_, fun _ h => h⟩
    apply on_bar.mpr
    have hle := ((o.bounds hc).2.2 (hi C) (o.bounds hc).2.1).1
    unfold legX
    exact ⟨le_rfl, by omega, rfl⟩

private def width (n : ℕ) := 10 * n + 1
private def height (n : ℕ) := 2 * spine n

private def inGrid (n : ℕ) (p : Point) := p.1 ≤ 16 * width n ∧ p.2 ≤ 16 * height n

private theorem Ordered.line_bounds (o : Ordered n cs) {L : Box} (hl : lines n cs L)
    {p : Point} (h : onLine L p) :
    32 ≤ p.1 ∧ p.1 + 32 ≤ 16 * width n ∧ 32 ≤ p.2 ∧ p.2 + 32 ≤ 16 * height n := by
  have hs : 16 ≤ spine n := by unfold spine; omega
  unfold width height
  rcases hl with ⟨a, ha, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
  · simp only [onLine, pole, trunkX] at h
    omega
  · have := (o.1 _ hc).2 _ (o.bounds hc).2.1
    have := o.level_bound hc
    have hh := on_bar.mp h
    unfold legX pageY at hh
    split at hh <;> omega
  · have := (o.1 _ hc).2 _ hk
    have := bend_bounds k ((o.1 _ hc).2 _ hk).2
    have := o.level_bound hc
    have hh := on_leg.mp h
    unfold legX pageY at hh
    split at hh <;> omega
  have := (o.1 _ hc).2 _ hk
  have := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have hh := on_arm.mp h
  unfold trunkX legX pageY at hh
  split at hh <;> omega

private theorem Ordered.bulb_clear (o : Ordered n cs) (j : ℕ) :
    ¬possible n cs (bulb n j).1 := by
  rintro (⟨L, hl, h⟩ | h | ⟨x, y, hx, _⟩)
  · have hpos : 0 < trunkX j := by unfold trunkX; omega
    simp only [bulb, source] at h
    rcases hl with ⟨a, _, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
    · simp only [onLine, pole] at h
      omega
    · have := o.level_bound hc
      have he := on_bar.mp h
      simp only [pageY] at he
      split at he <;> omega
    · have := on_leg.mp h
      omega
    · have := bend_bounds k ((o.1 _ hc).2 _ hk).2
      have hs : 16 ≤ spine n := by unfold spine; omega
      have he := on_arm.mp h
      simp only [pageY] at he
      split at he <;> omega
  · simp only [acrossX, bulb, source] at h
    omega
  · simp only [bulb, source, trunkX] at hx
    omega

private theorem Ordered.lamp_clear (o : Ordered n cs) (hc : C ∈ cs) :
    ¬possible n cs (lamp n C).1 := by
  have hx : 0 < legX (lo C) := by unfold legX; omega
  let p := (16 * legX (lo C), 16 * pageY n C.1 (level C))
  have hp : onLine (bar n C) p := by
    apply on_bar.mpr
    have hle := ((o.bounds hc).2.2 (hi C) (o.bounds hc).2.1).1
    unfold p legX
    exact ⟨le_rfl, by omega, rfl⟩
  rintro (⟨L, hl, h⟩ | h | ⟨x, y, hm, _⟩)
  · have ha := hp.near h (e := 2) (by simp [p, IsStep, lamp, source]; omega)
    have hb : onLine L p := ha.resolve_left (by simp only [onLine, lamp, source, bar]; omega)
    rcases hl with ⟨j, _, rfl⟩ | ⟨D, hd, rfl | ⟨k, _, rfl | rfl⟩⟩
    · exact o.bar_pole hc hp j hb
    · obtain rfl := o.bar_bar hc hd hp hb
      simp only [onLine, lamp, source, bar] at h
      omega
    · simp only [lamp, source] at h
      have := on_leg.mp h
      omega
    exact o.bar_arm hc hp D k hb
  · simp only [acrossX, lamp, source] at h
    omega
  · simp only [lamp, source] at hm
    omega

/-! ### Static room hardware

Use integer points of a 16 by 16 square. Its clockwise ring is the boundary of `[4,12]²`.
On each open side two disjoint corridors at offsets 6 and 10 are available, one in each
direction. A switch can turn after its first step or run straight across to the next ring.
All the other background arrows are fixed, independently of any assignment. -/

private def gateY (n : ℕ) (C : Clause) :=
  if C.1 then pageY n C.1 (level C) - 2 else pageY n C.1 (level C) + 1

private def doorX (n : ℕ) (cs : List Clause) (x y : ℕ) : Prop :=
  0 < x ∧ x < width n ∧ y < height n ∧
    (¬rail n cs (16 * x, 16 * y + 8) ∨
      ∃ C ∈ cs, ∃ k ∈ C.2, legX k = x ∧ gateY n C = y)

private def doorY (n : ℕ) (cs : List Clause) (x y : ℕ) : Prop :=
  x < width n ∧ 0 < y ∧ y < height n ∧ ¬rail n cs (16 * x + 8, 16 * y)

private def dark (n : ℕ) (cs : List Clause) (p : Point) : Prop :=
  rail n cs p ∨ (acrossX p ∧ doorX n cs ((p.1 + 3) / 16) (p.2 / 16)) ∨
    (acrossX p.swap ∧ doorY n cs (p.1 / 16) ((p.2 + 3) / 16))

private theorem dark.possible {p : Point} (h : dark n cs p) : possible n cs p := by
  rcases h with h | h | ⟨h, _, _, _, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h.1)
  right; right
  simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at h
  exact ⟨_, _, by omega, by omega, by omega, he⟩

private def ring (u v : ℕ) : Prop :=
  4 ≤ u ∧ u ≤ 12 ∧ 4 ≤ v ∧ v ≤ 12 ∧ (u = 4 ∨ u = 12 ∨ v = 4 ∨ v = 12)

private def clockwise (u v : ℕ) : ℕ :=
  if v = 12 ∧ u < 12 then 0 else if u = 12 ∧ 4 < v then 3 else
  if v = 4 ∧ 4 < u then 2 else 1

private def filler (n : ℕ) (p : Point) : ℕ :=
  if p.2 = 16 * height n then 3 else
  if p.2 % 16 < 4 then 1 else if 12 < p.2 % 16 then 3 else
  if p.1 = 16 * width n then 2 else if p.1 % 16 < 4 then 0 else 2

open Classical in
private noncomputable def arrow (n : ℕ) (cs : List Clause) (p : Point) : ℕ :=
  let u := p.1 % 16
  let v := p.2 % 16
  let a := p.1 / 16
  let b := p.2 / 16
  if ring u v then
    if u = 6 ∧ v = 12 ∧ doorY n cs a (b + 1) then 1 else
    if u = 12 ∧ v = 10 ∧ doorX n cs (a + 1) b then 0 else
    if u = 10 ∧ v = 4 ∧ doorY n cs a b then 3 else
    if u = 4 ∧ v = 6 ∧ doorX n cs a b then 2 else clockwise u v
  else filler n p

private def isBulb (n : ℕ) (p : Point) := ∃ j ∈ List.range n, (bulb n j).1 = p
private def isLamp (n : ℕ) (cs : List Clause) (p : Point) := ∃ C ∈ cs, (lamp n C).1 = p

open Classical in
private noncomputable def fire (n : ℕ) (cs : List Clause) (p : Point) : Firefly :=
  (p, if isBulb n p then (0, true, 1) else if isLamp n cs p then (0, true, 4)
    else (arrow n cs p, false, 0))

open Classical in
private noncomputable def board (n : ℕ) (cs : List Clause) : HotaruBeamInstance :=
  let w := 16 * width n + 1
  let h := 16 * height n + 1
  (List.replicate w true, List.replicate h true,
    (((List.range w) ×ˢ (List.range h)).filter fun p => decide (¬dark n cs p)).map
      (fire n cs))

private theorem fire_mem {F : Firefly} : F ∈ (board n cs).2.2 ↔
    inGrid n F.1 ∧ ¬dark n cs F.1 ∧ fire n cs F.1 = F := by
  simp only [board, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h, hd⟩, rfl⟩
    rw [List.mem_product, List.mem_range, List.mem_range] at h
    exact ⟨⟨Nat.lt_succ_iff.mp h.1, Nat.lt_succ_iff.mp h.2⟩, hd, rfl⟩
  rintro ⟨h, hd, he⟩
  exact ⟨F.1, ⟨List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le h.1),
    List.mem_range.mpr (Nat.lt_succ_of_le h.2)⟩, hd⟩, he⟩

private theorem vacant_board {p : Point} : vacant (board n cs) p ↔ inGrid n p ∧ dark n cs p := by
  simp only [vacant, board, List.length_replicate, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hx, hy, he⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    by_contra h
    exact he (fire n cs p) (fire_mem.mpr ⟨⟨hx, hy⟩, h, rfl⟩) rfl
  rintro ⟨⟨hx, hy⟩, hd⟩
  exact ⟨hx, hy, fun F h he => (fire_mem.mp h).2.1 (he ▸ hd)⟩

private theorem board_wellFormed : WellFormed (board n cs) := by
  refine ⟨by simp [board], by simp [board], ?_, ?_⟩
  · intro F hf
    obtain ⟨⟨hx, hy⟩, _, he⟩ := fire_mem.mp hf
    simp only [board, List.length_replicate]
    refine ⟨Nat.lt_succ_of_le hx, Nat.lt_succ_of_le hy, ?_⟩
    suffices ∀ p, (fire n cs p).2.1 < 4 ∧
        ((fire n cs p).2.2.1 = false → (fire n cs p).2.2.2 = 0) by rw [← he]; apply this
    intro p
    have h : arrow n cs p < 4 := by
      simp only [arrow, clockwise, filler]
      split_ifs <;> decide
    unfold fire
    split_ifs <;> simp [h]
  · simp only [board, List.map_map]
    change (List.map id _).Nodup
    rw [List.map_id]
    exact (List.nodup_range.product List.nodup_range).filter _

private theorem Ordered.board_sound (o : Ordered n cs) (sol : HotaruBeamFeasible (board n cs)) :
    ∃ v, ∀ C ∈ cs, readsLeg v C := by
  refine o.sound board_wellFormed (fun _ h => (vacant_board.mp h).2.possible) ?_ ?_ ?_ sol
  · rintro p ⟨L, hL, hp⟩
    obtain ⟨_, hx, _, hy⟩ := o.line_bounds hL hp
    exact vacant_board.mpr ⟨⟨by omega, by omega⟩, Or.inl ⟨L, hL, hp⟩⟩
  · intro j hj
    have hb : isBulb n (bulb n j).1 := ⟨j, List.mem_range.mpr hj, rfl⟩
    refine fire_mem.mpr ⟨?_, fun h => o.bulb_clear j h.possible, ?_⟩
    · simp only [inGrid, width, height, bulb, source, trunkX]
      omega
    rw [fire, ite_eq_left hb]
    rfl
  · intro C hc
    have hL : isLamp n cs (lamp n C).1 := ⟨C, hc, rfl⟩
    have ht := o.level_bound hc
    have hb : ¬isBulb n (lamp n C).1 := by
      rintro ⟨j, _, h⟩
      simp only [bulb, source, lamp, Prod.ext_iff, pageY] at h
      split at h <;> omega
    refine fire_mem.mpr ⟨?_, fun h => o.lamp_clear hc h.possible, ?_⟩
    · have := (o.1 _ hc).2 _ (o.bounds hc).1
      simp only [inGrid, width, height, lamp, source, legX, pageY]
      split <;> omega
    rw [fire, ite_eq_right hb, ite_eq_left hL]
    rfl

private noncomputable def incidenceBoard (rs : Rows) (xs : List ℕ) :=
  board (countVars rs.length xs.length) (book rs xs)

private theorem incidence_sound {m : ℕ} {rs : Rows} {xs : List ℕ}
    (hw : ExactHittingSet.WellFormed (m, rs)) (hx : xs.Nodup)
    (hc : ∀ x, x ∈ xs ↔ x ∈ rs.flatten) (hn : 0 < xs.length)
    (h : HotaruBeamFeasible (incidenceBoard rs xs)) :
    ExactHittingSet.ExactHittingSetFeasible (m, rs) :=
  (cells_iff hw hx hc hn).mp ((book_iff rs xs).mp ((ordered_book rs xs).board_sound h))

/-! ### Cutting unused legs

Give the trunks the lowest ranks, then the arms and the vertical legs in order away from
the spine. A bar is rooted at the leg selected by the clause and rises in both horizontal
directions. On every unselected leg the missing edge leaves one unit hanging from the bar;
its endpoint has the highest rank. -/

private abbrev Choice := Clause → ℕ

private def cut (n : ℕ) (cs : List Clause) (s : Choice) (x y : ℕ) :=
  ∃ C ∈ cs, ∃ k ∈ C.2, legX k = x ∧ gateY n C = y ∧ k ≠ s C

private def panel (n : ℕ) (cs : List Clause) (s : Choice) (p q : Point) :=
  (q = (p.1 + 1, p.2) ∧ rail n cs (16 * p.1 + 8, 16 * p.2)) ∨
  (q = (p.1, p.2 + 1) ∧ rail n cs (16 * p.1, 16 * p.2 + 8) ∧ ¬cut n cs s p.1 p.2)

private def wall (n : ℕ) (cs : List Clause) (s : Choice) (p q : Point) :=
  panel n cs s p q ∨ panel n cs s q p

private def scale (p : Point) : Point := (16 * p.1, 16 * p.2)
private def tier (n : ℕ) := width n + height n + 1
private def outward (p : Point) (b : Bool) : Point :=
  (p.1, if b then p.2 + 1 else p.2 - 1)
private def inward (p : Point) (b : Bool) : Point := outward p (!b)

private abbrev Mark := ℕ × Point
private def poleMark (p : Point) : Mark := (p.2, (p.1, p.2 - 1))
private def armMark (n : ℕ) (p : Point) : Mark := (tier n + p.1, (p.1 - 1, p.2))
private def legMark (n : ℕ) (s : Choice) (p : Point) (C : Clause) (k : ℕ) : Mark :=
  if k ≠ s C ∧ (outward p C.1).2 = pageY n C.1 (level C) then
    (4 * tier n, outward p C.1)
  else (2 * tier n + (if C.1 then p.2 else height n - p.2), inward p C.1)
private def barMark (n : ℕ) (s : Choice) (p : Point) (C : Clause) : Mark :=
  let x := legX (s C)
  (3 * tier n + (p.1 - x) + (x - p.1),
    if p.1 < x then (p.1 + 1, p.2) else if x < p.1 then (p.1 - 1, p.2) else inward p C.1)

private inductive Marks (n : ℕ) (cs : List Clause) (s : Choice) (p : Point) : Mark → Prop
  | trunk (j : ℕ) (h : onLine (pole n j) (scale p)) : Marks n cs s p (poleMark p)
  | branch {C : Clause} {k : ℕ} (hc : C ∈ cs) (hk : k ∈ C.2) (h : onLine (arm n C k) (scale p))
      (hne : scale p ≠ port n C.1 k) : Marks n cs s p (armMark n p)
  | stem {C : Clause} {k : ℕ} (hc : C ∈ cs) (hk : k ∈ C.2) (h : onLine (leg n C k) (scale p))
      (hb : scale p ≠ socket n C k) (ha : scale p ≠ elbow n C k) :
      Marks n cs s p (legMark n s p C k)
  | top {C : Clause} (hc : C ∈ cs) (h : onLine (bar n C) (scale p)) :
      Marks n cs s p (barMark n s p C)

private theorem Ordered.unique_mark (o : Ordered n cs) {s : Choice} {u v : Mark}
    (hu : Marks n cs s p u) (hv : Marks n cs s p v) : u = v := by
  cases hu with
  | trunk j h =>
    cases hv with
    | trunk => rfl
    | branch hc hk g hn => exact (hn (o.arm_pole hc hk g h).2).elim
    | stem hc hk g => exact (o.leg_pole hc hk g j h).elim
    | top hc g => exact (o.bar_pole hc g j h).elim
  | branch hc hk h hn =>
    cases hv with
    | trunk j g => exact (hn (o.arm_pole hc hk h g).2).elim
    | branch => rfl
    | stem hd hl g _ ha => exact (ha (o.leg_arm hd hc hl hk g h).2.2).elim
    | top hd g => exact (o.bar_arm hd g _ _ h).elim
  | stem hc hk h hb ha =>
    cases hv with
    | trunk j g => exact (o.leg_pole hc hk h j g).elim
    | branch hd hl g => exact (ha (o.leg_arm hc hd hk hl h g).2.2).elim
    | stem hd hl g =>
      obtain ⟨rfl, rfl⟩ := o.leg_leg hc hd hk hl h g
      rfl
    | top hd g =>
      obtain ⟨rfl, he⟩ := o.bar_leg hd hc hk g h
      exact (hb he).elim
  | top hc h =>
    cases hv with
    | trunk j g => exact (o.bar_pole hc h j g).elim
    | branch _ _ g => exact (o.bar_arm hc h _ _ g).elim
    | stem hd hl g hb =>
      obtain ⟨rfl, he⟩ := o.bar_leg hc hd hl h g
      exact (hb he).elim
    | top hd g => rw [o.bar_bar hc hd h g]

open Classical in
private noncomputable def mark (n : ℕ) (cs : List Clause) (s : Choice) (p : Point) : Mark :=
  if h : ∃ a, Marks n cs s p a then h.choose else (0, p)

private theorem Ordered.mark_eq (o : Ordered n cs) {s : Choice} {u : Mark} (h : Marks n cs s p u) :
    mark n cs s p = u := by
  rw [mark, dite_eq_left (show ∃ a, Marks n cs s p a from ⟨u, h⟩)]
  exact o.unique_mark (Exists.choose_spec _) h

private def rises (n : ℕ) (cs : List Clause) (s : Choice) (p q : Point) :=
  (mark n cs s p).1 < (mark n cs s q).1 ∧ (mark n cs s q).2 = p

private def ranked (n : ℕ) (cs : List Clause) (s : Choice) (p q : Point) :=
  rises n cs s p q ∨ rises n cs s q p

private theorem Ordered.arm_rank (o : Ordered n cs) (s : Choice) (hc : C ∈ cs) (hk : k ∈ C.2)
    {x y : ℕ} (h : onLine (arm n C k) (16 * x + 8, 16 * y)) :
    rises n cs s (x, y) (x + 1, y) := by
  obtain ⟨hx, hx', hy⟩ := on_arm.mp h
  have right : mark n cs s (x + 1, y) = armMark n (x + 1, y) := by
    apply o.mark_eq
    apply Marks.branch hc hk
    · rw [on_arm]; simp only [scale]; omega
    · simp only [scale, port, ne_eq, Prod.ext_iff]; omega
  unfold rises
  rw [right]
  by_cases he : x = trunkX (k / 4)
  · have ht : onLine (pole n (k / 4)) (scale (x, y)) := by
      have := bend_bounds k ((o.1 _ hc).2 _ hk).2
      have hs : 16 ≤ spine n := by unfold spine; omega
      simp only [onLine, scale, pole]
      unfold pageY at hy
      split at hy <;> omega
    rw [o.mark_eq (Marks.trunk _ ht)]
    have := o.line_bounds (L := arm n C k) (Or.inr ⟨C, hc, Or.inr ⟨k, hk, Or.inr rfl⟩⟩) h
    simp only [armMark, poleMark, tier, Nat.add_sub_cancel, and_true]
    omega
  · have hl : mark n cs s (x, y) = armMark n (x, y) := by
      apply o.mark_eq
      apply Marks.branch hc hk
      · rw [on_arm]; simp only [scale]; omega
      · simp only [scale, port, ne_eq, Prod.ext_iff]; omega
    rw [hl]
    simp [armMark]

private theorem Ordered.bar_rank (o : Ordered n cs) (s : Choice) (hc : C ∈ cs)
    {x y : ℕ} (h : onLine (bar n C) (16 * x + 8, 16 * y)) :
    ranked n cs s (x, y) (x + 1, y) := by
  obtain ⟨hx, hx', hy⟩ := on_bar.mp h
  have h₁ : onLine (bar n C) (scale (x, y)) := by rw [on_bar]; simp only [scale]; omega
  have h₂ : onLine (bar n C) (scale (x + 1, y)) := by rw [on_bar]; simp only [scale]; omega
  unfold ranked rises
  rw [o.mark_eq (Marks.top hc h₁), o.mark_eq (Marks.top hc h₂)]
  by_cases he : x < legX (s C)
  · right
    simp only [barMark, ite_eq_left he, and_true]
    omega
  left
  have he' : legX (s C) < x + 1 := by omega
  simp only [barMark, ite_eq_right (not_lt.mpr he'.le), ite_eq_left he', Nat.add_sub_cancel,
    and_true]
  omega

private theorem Ordered.leg_mark (o : Ordered n cs) (s : Choice) (hc : C ∈ cs) (hk : k ∈ C.2)
    {p : Point} (h : onLine (leg n C k) (scale p)) : mark n cs s p =
    if p.2 = pageY n C.1 (level C) then barMark n s p C
    else if p.2 = pageY n C.1 (bendY k) then armMark n p else legMark n s p C k := by
  have hx := (on_leg.mp h).1
  simp only [scale] at hx
  split
  · apply o.mark_eq
    apply Marks.top hc
    obtain ⟨ha, hb⟩ := (o.bounds hc).2.2 _ hk
    rw [on_bar]
    simp only [scale, legX] at hx ⊢
    omega
  split
  · apply o.mark_eq
    apply Marks.branch hc hk
    · rw [on_arm]
      rw [legX_eq] at hx ⊢
      simp only [scale]
      omega
    · rw [legX_eq] at hx
      simp only [scale, port, ne_eq, Prod.ext_iff]
      omega
  · apply o.mark_eq
    apply Marks.stem hc hk h <;> simp only [scale, socket, elbow, ne_eq, Prod.ext_iff] <;> omega

private theorem Ordered.leg_rank (o : Ordered n cs) {s : Choice} (sel : ∀ C ∈ cs, s C ∈ C.2)
    (hc : C ∈ cs) (hk : k ∈ C.2) {x y : ℕ} (h : onLine (leg n C k) (16 * x, 16 * y + 8))
    (keep : ¬cut n cs s x y) : ranked n cs s (x, y) (x, y + 1) := by
  have h₁ : onLine (leg n C k) (scale (x, y)) := by
    simp only [scale, onLine] at *
    omega
  have h₂ : onLine (leg n C k) (scale (x, y + 1)) := by
    simp only [scale, onLine] at *
    omega
  unfold ranked rises
  rw [o.leg_mark s hc hk h₁, o.leg_mark s hc hk h₂]
  have ha := o.level_bound hc
  have hb := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have hwidth : legX (s C) < width n := by
    have := (o.1 _ hc).2 _ (sel C hc)
    unfold legX width
    omega
  have hw : x < width n ∧ y + 1 < height n := by
    have := o.line_bounds (L := leg n C k) (Or.inr ⟨C, hc, Or.inr ⟨k, hk, Or.inl rfl⟩⟩) h
    omega
  obtain ⟨hx, hy⟩ := on_leg.mp h
  have he : x = legX k := by omega
  have notCut : k ≠ s C → gateY n C ≠ y :=
    fun hn hg => keep ⟨C, hc, k, hk, he.symm, hg, hn⟩
  have ht : width n + height n < tier n := Nat.lt_succ_self _
  by_cases hs : k = s C
  · have hxs := he.trans (congrArg legX hs)
    rw [hs] at hb hy
    simp only [barMark, legMark, armMark, inward, outward, hxs, hs, ne_eq, not_true_eq_false,
      false_and, ↓reduceIte, lt_self_iff_false, Nat.sub_self, Nat.add_zero]
    cases hpage : C.1 <;>
      simp only [pageY, hpage, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        add_tsub_cancel_right] at hy ⊢ <;>
      split_ifs <;> first | omega | (simp only [Prod.mk.injEq, true_and, and_true]; omega)
  · specialize notCut hs
    simp only [barMark, legMark, armMark, inward, outward]
    cases hpage : C.1 <;>
      simp only [gateY, pageY, hpage, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, ne_eq, add_tsub_cancel_right] at hy notCut ⊢ <;>
      split_ifs <;> first | omega | (simp only [Prod.mk.injEq, true_and, and_true]; omega)

private theorem Ordered.panel_rank (o : Ordered n cs) {s : Choice} (sel : ∀ C ∈ cs, s C ∈ C.2)
    (h : panel n cs s p q) : inside (width n) (height n) p ∧ inside (width n) (height n) q ∧
      ranked n cs s p q := by
  rcases h with ⟨rfl, L, hl, hp⟩ | ⟨rfl, ⟨L, hl, hp⟩, keep⟩
  · have hb := o.line_bounds hl hp
    refine ⟨by unfold inside; omega, by unfold inside; omega, ?_⟩
    rcases hl with ⟨j, _, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
    · simp only [onLine, pole] at hp
      omega
    · exact o.bar_rank s hc hp
    · have := on_leg.mp hp
      omega
    exact Or.inl (o.arm_rank s hc hk hp)
  · have hb := o.line_bounds hl hp
    refine ⟨by unfold inside; omega, by unfold inside; omega, ?_⟩
    rcases hl with ⟨j, _, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
    · left
      have h₁ : onLine (pole n j) (scale p) := by simp only [onLine, scale] at hp ⊢; omega
      have h₂ : onLine (pole n j) (scale (p.1, p.2 + 1)) := by
        simp only [onLine, scale] at hp ⊢; omega
      unfold rises
      rw [o.mark_eq (Marks.trunk j h₁), o.mark_eq (Marks.trunk j h₂)]
      simp [poleMark]
    · have := on_bar.mp hp
      omega
    · exact o.leg_rank sel hc hk hp keep
    have := on_arm.mp hp
    omega

private noncomputable def Ordered.forest (o : Ordered n cs) {s : Choice}
    (sel : ∀ C ∈ cs, s C ∈ C.2) : Forest (width n) (height n) (wall n cs s) where
  symm h := Or.symm h
  interior := by
    rintro p q (h | h)
    · exact (o.panel_rank sel h).1
    exact (o.panel_rank sel h).2.1
  height p := (mark n cs s p).1
  bound := ((Finset.range (width n)) ×ˢ (Finset.range (height n))).sup
    (fun p => (mark n cs s p).1)
  bounded := by
    intro p hp
    apply Finset.le_sup (f := fun p => (mark n cs s p).1)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2.1, Finset.mem_range.mpr hp.2.2.2⟩
  parent p := (mark n cs s p).2
  rises := by
    intro p q h hne
    have hr : ranked n cs s p q := by
      rcases h with h | h
      · exact (o.panel_rank sel h).2.2
      exact Or.symm (o.panel_rank sel h).2.2
    exact (hr.resolve_right (fun h => hne h.2)).1

/-! ### Reservations of interior points

The reverse implication did not require guessing the rest of a solution. For the forward
implication we reserve space for every beam. A clause may reserve its whole bar, since no
other clause needs it. It may reserve only its chosen leg and arm. -/

private structure Picks (cs : List Clause) where
  bit : ℕ → Bool
  legAt : Choice
  valid : ∀ C ∈ cs, legAt C ∈ C.2
  trueAt : ∀ C ∈ cs, bit (legAt C / 4) = C.1

private def tip (n : ℕ) (C : Clause) (k : ℕ) : Point := outward (port n C.1 k) C.1

private def lowHalf (n : ℕ) (b : Bool) (p : Point) :=
  if b then p.2 ≤ 16 * spine n else 16 * spine n ≤ p.2

private def shadow (n : ℕ) (v : ℕ → Bool) (j : ℕ) (p : Point) :=
  onLine (pole n j) p ∧ lowHalf n (v j) p

private def sweep (n : ℕ) (C : Clause) (k : ℕ) (p : Point) :=
  onLine (bar n C) p ∨ onLine (leg n C k) p ∨ onLine (arm n C k) p ∨ p = tip n C k

private theorem tip_on (h : k % 4 < 3) :
    onLine (pole n (k / 4)) (tip n C k) ∧ (tip n C k).2 % 16 ≠ 0 := by
  have := bend_bounds k h
  have hs : 16 ≤ spine n := by unfold spine; omega
  cases he : C.1 <;> simp only [onLine, tip, pole, outward, port, he, pageY, Bool.false_eq_true,
    ↓reduceIte] <;> omega

private theorem free_port (h : k % 4 < 3) (s : Bool) :
    ¬lowHalf n s (port n s k) ∧ ¬lowHalf n s (outward (port n s k) s) := by
  have := bend_bounds k h
  have hs : 16 ≤ spine n := by unfold spine; omega
  cases s <;> simp only [lowHalf, port, pageY, outward, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem Ordered.tip_unique (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) (h : tip n C k = tip n D l) : C = D := by
  have h₁ := (o.1 _ hc).2 _ hk
  have h₂ := (o.1 _ hd).2 _ hl
  have := bend_bounds k h₁.2
  have := bend_bounds l h₂.2
  have hs : 16 ≤ spine n := by unfold spine; omega
  simp only [tip, port, outward, Prod.ext_iff, trunkX] at h
  have hp : C.1 = D.1 ∧ bendY k = bendY l := by
    cases a : C.1 <;> cases b : D.1 <;> simp [pageY, a, b] at h ⊢ <;> omega
  have he : k = l := by unfold bendY at hp; omega
  subst l
  exact o.exclusive hc hd hp.1 hk hl

private theorem Ordered.sweep_pole (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2)
    (h : sweep n C k p) {j : ℕ} (g : onLine (pole n j) p) :
    j = k / 4 ∧ (p = port n C.1 k ∨ p = tip n C k) := by
  rcases h with h | h | h | rfl
  · exact (o.bar_pole hc h j g).elim
  · exact (o.leg_pole hc hk h j g).elim
  · exact (o.arm_pole hc hk h g).imp_right Or.inl
  · simp only [onLine, pole, tip, outward, port, trunkX] at g
    exact ⟨by omega, Or.inr rfl⟩

private theorem Ordered.sweep_tip (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) (h : sweep n C k (tip n D l)) : C = D := by
  obtain ⟨ht, hm⟩ := tip_on (n := n) (C := D) ((o.1 _ hd).2 _ hl).2
  rcases (o.sweep_pole hc hk h ht).2 with he | he
  · rw [he] at hm
    simp [port] at hm
  exact o.tip_unique hc hd hk hl he.symm

private theorem Ordered.sweep_unique (o : Ordered n cs) (hc : C ∈ cs) (hd : D ∈ cs)
    (hk : k ∈ C.2) {l : ℕ} (hl : l ∈ D.2) (h : sweep n C k p) (g : sweep n D l p) : C = D := by
  by_cases he : p = tip n C k
  · exact (o.sweep_tip hd hc hl hk (he ▸ g)).symm
  by_cases hf : p = tip n D l
  · exact o.sweep_tip hc hd hk hl (hf ▸ h)
  rcases h with h | h | h | h <;> rcases g with g | g | g | g <;> try contradiction
  · exact o.bar_bar hc hd h g
  · exact (o.bar_leg hc hd hl h g).1
  · exact (o.bar_arm hc h _ _ g).elim
  · exact (o.bar_leg hd hc hk g h).1.symm
  · exact (o.leg_leg hc hd hk hl h g).1
  · exact (o.leg_arm hc hd hk hl h g).1
  · exact (o.bar_arm hd g _ _ h).elim
  · exact (o.leg_arm hd hc hl hk g h).1.symm
  exact (o.arm_arm hc hd hk hl h g).1

private theorem Ordered.no_shadow (o : Ordered n cs) (s : Picks cs) (hc : C ∈ cs)
    (h : sweep n C (s.legAt C) p) (j : ℕ) : ¬shadow n s.bit j p := by
  rintro ⟨hp, hs⟩
  obtain ⟨rfl, he⟩ := o.sweep_pole hc (s.valid _ hc) h hp
  rw [s.trueAt _ hc] at hs
  have hfree := free_port (n := n) ((o.1 _ hc).2 _ (s.valid _ hc)).2 C.1
  rcases he with rfl | rfl
  · exact hfree.1 hs
  exact hfree.2 hs

private def logic (n : ℕ) (s : Picks cs) (p a : Point) : Prop :=
  (∃ j < n, a = (bulb n j).1 ∧ shadow n s.bit j p) ∨
    ∃ C ∈ cs, a = (lamp n C).1 ∧ sweep n C (s.legAt C) p

private theorem Ordered.logic_unique (o : Ordered n cs) {s : Picks cs} {a b : Point}
    (ha : logic n s p a) (hb : logic n s p b) : a = b := by
  rcases ha with ⟨j, _, rfl, h⟩ | ⟨C, hc, rfl, h⟩ <;>
    rcases hb with ⟨i, _, rfl, g⟩ | ⟨D, hd, rfl, g⟩
  · have ht := h.1
    have hu := g.1
    simp only [onLine, pole, trunkX] at ht hu
    rw [show j = i by omega]
  · exact (o.no_shadow s hd g _ h).elim
  · exact (o.no_shadow s hc h _ g).elim
  rw [o.sweep_unique hc hd (s.valid _ hc) (s.valid _ hd) h g]

private theorem Ordered.logic_rail (o : Ordered n cs) {s : Picks cs} {a : Point}
    (ha : logic n s p a) : rail n cs p := by
  rcases ha with ⟨j, hj, _, h⟩ | ⟨C, hc, _, h⟩
  · exact ⟨_, Or.inl ⟨j, hj, rfl⟩, h.1⟩
  have hk := s.valid C hc
  rcases h with h | h | h | rfl
  · exact ⟨_, Or.inr ⟨C, hc, Or.inl rfl⟩, h⟩
  · exact ⟨_, Or.inr ⟨C, hc, Or.inr ⟨_, hk, Or.inl rfl⟩⟩, h⟩
  · exact ⟨_, Or.inr ⟨C, hc, Or.inr ⟨_, hk, Or.inr rfl⟩⟩, h⟩
  obtain ⟨hj, hb⟩ := (o.1 C hc).2 _ hk
  exact ⟨_, Or.inl ⟨_, hj, rfl⟩, (tip_on hb).1⟩

private def launchX (p : Point) : Point :=
  let x := 16 * ((p.1 + 3) / 16)
  (if p.2 % 16 = 6 then x + 4 else x - 4, p.2)

private def launchY (p : Point) : Point :=
  let y := 16 * ((p.2 + 3) / 16)
  (p.1, if p.1 % 16 = 6 then y - 4 else y + 4)

private def passage (n : ℕ) (cs : List Clause) (s : Choice) (p a : Point) : Prop :=
  (acrossX p ∧ a = launchX p ∧ (rail n cs p → cut n cs s (p.1 / 16) (p.2 / 16))) ∨
  (acrossX p.swap ∧ a = launchY p ∧ ¬rail n cs p)

private def reserve (n : ℕ) (s : Picks cs) (p a : Point) : Prop :=
  logic n s p a ∨ passage n cs s.legAt p a

private theorem Ordered.cut_free (o : Ordered n cs) {s : Picks cs} {a : Point}
    (h : logic n s p a) (hgap : acrossX p) (hcut : cut n cs s.legAt (p.1 / 16) (p.2 / 16)) :
    False := by
  have hx : p.1 % 16 = 0 := by
    have := (o.logic_rail h).grid
    unfold acrossX at hgap
    omega
  obtain ⟨C, hc, k, hk, h₁, h₂, hn⟩ := hcut
  have ht := o.level_bound hc
  have hb := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have hv : onLine (leg n C k) p := by
    rw [on_leg]
    cases he : C.1 <;> simp [gateY, pageY, he] at h₂ ⊢ <;> omega
  rcases h with ⟨j, _, _, h⟩ | ⟨D, hd, _, h⟩
  · exact o.leg_pole hc hk hv j h.1
  have hne : p.2 % 16 ≠ 0 := by unfold acrossX at hgap; omega
  rcases h with h | h | h | rfl
  · have := (on_bar.mp h).2.2
    omega
  · obtain ⟨rfl, he⟩ := o.leg_leg hc hd hk (s.valid _ hd) hv h
    exact hn he
  · have := (on_arm.mp h).2.2
    omega
  exact o.leg_pole hc hk hv _ (tip_on ((o.1 _ hd).2 _ (s.valid _ hd)).2).1

private theorem Ordered.reserve_unique (o : Ordered n cs) {s : Picks cs} {a b : Point}
    (ha : reserve n s p a) (hb : reserve n s p b) : a = b := by
  have disjoint {c f : Point} (l : logic n s p c) (r : passage n cs s.legAt p f) : False := by
    rcases r with ⟨h, _, he⟩ | ⟨_, _, he⟩
    · exact o.cut_free l h (he (o.logic_rail l))
    exact he (o.logic_rail l)
  rcases ha with l | l <;> rcases hb with r | r
  · exact o.logic_unique l r
  · exact (disjoint l r).elim
  · exact (disjoint r l).elim
  rcases l with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> rcases r with ⟨g, rfl, _⟩ | ⟨g, rfl, _⟩ <;>
    first | rfl | (simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at h g; omega)

/-! ### Building paths backwards from their targets -/

private def Trip (I : HotaruBeamInstance) (p : Point) (d b : ℕ) (G : Firefly)
    (area : Point → Prop) :=
  ∃ B, BeamOK I (p, d, true, b) G B ∧ B.dropLast.Nodup ∧ ∀ q ∈ B.dropLast, area q

variable {I : HotaruBeamInstance} {G : Firefly} {A B : Point → Prop} {b : ℕ}

private theorem Trip.finish (step : IsStep p G.1 d) (bound : d < 4)
    (hg : G.1.1 < I.1.length ∧ G.1.2 < I.2.1.length) (ok : ¬IsStep G.1 p G.2.1) :
    Trip I p d 0 G A := by
  refine ⟨[G.1], ⟨by simp, step, ?_, ?_, ?_, rfl, ok, fun _ => rfl⟩, by simp, by simp⟩
  · exact List.isChain_cons_cons.mpr ⟨⟨d, bound, step⟩, List.isChain_singleton _⟩
  · simpa using hg
  simp

private theorem Trip.add (t : Trip I q e b G B) (step : IsStep p q d) (bound : d < 4)
    (free : vacant I q) (here : A q) (disjoint : ¬B q) (inc : ∀ x, B x → A x) :
    Trip I p d (b + if d = e then 0 else 1) G A := by
  obtain ⟨_ | ⟨r, l⟩, ⟨hne, hstep, hc, hg, hv, ht, ha, hn⟩, hnd, hu⟩ := t
  · contradiction
  refine ⟨q :: r :: l, ⟨by simp, step, List.isChain_cons_cons.mpr ⟨⟨d, bound, step⟩, hc⟩,
    ?_, ?_, ht, ha, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨free.1, free.2.1⟩
    exact hg x h
  · rintro (_ | j) hj F hF
    · exact free.2.2 F hF
    exact hv j (by simp only [List.length_cons] at hj ⊢; omega) F hF
  · intro _
    rw [bends_cons step (show IsStep q r e from hstep) l]
    exact congrArg (· + if d = e then 0 else 1) (hn rfl)
  · rw [List.dropLast_cons_of_ne_nil (by simp), List.nodup_cons]
    exact ⟨fun h => disjoint (hu _ h), hnd⟩
  · rw [List.dropLast_cons_of_ne_nil (by simp), List.forall_mem_cons]
    exact ⟨here, fun x hx => inc _ (hu x hx)⟩

/-- Prepend a nonempty straight run. Its endpoint is empty and belongs to the run, not
to the continuation. Only the join can increase the number of bends. -/
private theorem Trip.run (f : ℕ → Point) (m : ℕ) (t : Trip I (f (m + 1)) e b G B)
    (bound : d < 4) (step : ∀ j ≤ m, IsStep (f j) (f (j + 1)) d)
    (inj : ∀ i j, i < j → j ≤ m → f (i + 1) ≠ f (j + 1))
    (free : ∀ j ≤ m, vacant I (f (j + 1))) (here : ∀ j ≤ m, A (f (j + 1)))
    (disjoint : ∀ j ≤ m, ¬B (f (j + 1))) (inc : ∀ x, B x → A x) :
    Trip I (f 0) d (b + if d = e then 0 else 1) G A := by
  induction m generalizing f A with
  | zero =>
    exact t.add (step _ le_rfl) bound (free _ le_rfl) (here _ le_rfl) (disjoint _ le_rfl) inc
  | succ m ih =>
    let D (x : Point) := A x ∧ f 1 ≠ x
    have h : Trip I (f 1) d (b + if d = e then 0 else 1) G D := by
      apply ih (fun i => f (i + 1)) t
      · exact fun j hj => step _ (by omega)
      · exact fun i j hij hj => inj _ _ (by omega) (by omega)
      · exact fun j hj => free _ (by omega)
      · exact fun j hj => ⟨here _ (by omega), inj 0 (j + 1) (by omega) (by omega)⟩
      · exact fun j hj => disjoint _ (by omega)
      · exact fun x hx => ⟨inc _ hx, fun he => disjoint 0 (by omega) (he.symm ▸ hx)⟩
    have h₀ : 0 ≤ m + 1 := Nat.zero_le _
    simpa only [↓reduceIte, Nat.add_zero] using h.add (step 0 h₀) bound (free 0 h₀)
      (here 0 h₀) (fun he => he.2 rfl) (fun _ hx => hx.1)

private def live (n : ℕ) (cs : List Clause) (p : Point) := inGrid n p ∧ ¬dark n cs p

private theorem live.mem {p : Point} (h : live n cs p) : fire n cs p ∈ (board n cs).2.2 :=
  fire_mem.mpr ⟨h.1, h.2, rfl⟩

private theorem live.bound {p : Point} (h : live n cs p) :
    (fire n cs p).1.1 < (board n cs).1.length ∧
      (fire n cs p).1.2 < (board n cs).2.1.length := by
  simp only [board, List.length_replicate]
  exact ⟨Nat.lt_succ_of_le h.1.1, Nat.lt_succ_of_le h.1.2⟩

private def Flight (n : ℕ) (s : Picks cs) (a z : Point) : Prop :=
  live n cs z ∧ ∃ b, ((fire n cs a).2.2.1 = true → (fire n cs a).2.2.2 = b) ∧
    Trip (board n cs) a (fire n cs a).2.1 b (fire n cs z) (fun p => reserve n s p a)

private theorem Ordered.feasible (o : Ordered n cs) {s : Picks cs} (E : Point → Point → Prop)
    (start : Point) (liveStart : live n cs start)
    (fly : ∀ p, live n cs p → ∃ q, E p q ∧ Flight n s p q)
    (connected : ∀ c : Point → Prop, c start →
      (∀ p, live n cs p → ∃ q, E p q ∧ c p = c q) → ∀ p, live n cs p → c p) :
    HotaruBeamFeasible (board n cs) := by
  classical
  let fs := (board n cs).2.2
  let pos (i : Fin fs.length) := fs[i].1
  have atSite (i) : live n cs (pos i) ∧ fire n cs (pos i) = fs[i] := by
    obtain ⟨hg, hd, he⟩ := (fire_mem (n := n) (cs := cs) (F := fs[i])).mp (List.getElem_mem i.isLt)
    exact ⟨⟨hg, hd⟩, he⟩
  have inj : Function.Injective pos := by
    intro f g h
    have hn := board_wellFormed (n := n) (cs := cs) |>.2.2.2
    rw [List.nodup_iff_injective_get] at hn
    have e := hn (a₁ := ⟨f.val, by simp [fs]⟩) (a₂ := ⟨g.val, by simp [fs]⟩)
      (by simp only [List.get_eq_getElem, List.getElem_map]; exact h)
    exact Fin.ext (Fin.mk.inj e)
  have spec (i : Fin fs.length) : ∃ (t : Fin fs.length) (path : List Point),
      E (pos i) (pos t) ∧ BeamOK (board n cs) fs[i] fs[t] path ∧ path.dropLast.Nodup ∧
        ∀ p ∈ path.dropLast, reserve n s p (pos i) := by
    obtain ⟨hl, he⟩ := atSite i
    obtain ⟨z, haz, hz, b, hb, path, hok, hnd, huse⟩ := fly _ hl
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hz.mem
    change fs[t] = fire n cs z at ht
    have hz' : pos t = z := congrArg Prod.fst ht
    refine ⟨t, path, hz'.symm ▸ haz, ?_, hnd, huse⟩
    rw [ht]
    rw [he] at hok hb
    obtain ⟨hne, hstep, hc, hg, hf, hend, ha, hn⟩ := hok
    exact ⟨hne, hstep, hc, hg, hf, hend, ha, fun h => (hn rfl).trans (hb h).symm⟩
  choose next path hs using spec
  refine ⟨path, next, fun i => (hs i).2.1, ?_, ?_⟩
  · intro i j a ha b hb heq
    have h₁ : a < (path i).dropLast.length := by simpa only [List.length_dropLast] using ha
    have h₂ : b < (path j).dropLast.length := by simpa only [List.length_dropLast] using hb
    have eq : (path i).dropLast[a] = (path j).dropLast[b] := by
      rw [List.getElem_dropLast, List.getElem_dropLast]
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    have ri := (hs i).2.2.2 _ (List.getElem_mem h₁)
    have rj := (hs j).2.2.2 _ (List.getElem_mem h₂)
    rw [eq] at ri
    have eij := inj (o.reserve_unique ri rj)
    subst j
    exact ⟨rfl, (hs i).2.2.1.getElem_inj_iff.mp eq⟩
  · let G := SimpleGraph.fromRel fun i j => next i = j
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp liveStart.mem
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨r, fun i => ?_⟩
    let c (p : Point) := ∃ j, pos j = p ∧ G.Reachable r j
    have hroot : c start := ⟨r, congrArg Prod.fst hr, .rfl⟩
    have close (p) (h : live n cs p) : ∃ q, E p q ∧ c p = c q := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp h.mem
      have hp : pos j = p := congrArg Prod.fst hj
      have hedge : G.Reachable j (next j) := by
        by_cases hn : j = next j
        · exact hn ▸ SimpleGraph.Reachable.rfl
        exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, Or.inl rfl⟩)
      rw [← hp]
      refine ⟨_, (hs j).1, propext ?_⟩
      constructor
      · rintro ⟨l, he, hl⟩
        obtain rfl := inj he
        exact ⟨_, rfl, hl.trans hedge⟩
      rintro ⟨l, he, hl⟩
      have hd := inj he
      rw [hd] at hl
      exact ⟨_, rfl, hl.trans hedge.symm⟩
    obtain ⟨j, he, hj⟩ := connected c hroot close (pos i) (atSite i).1
    obtain rfl := inj he
    exact hj

private def directed (p q : Point) (d : ℕ) :=
  (d = 0 ∧ p.1 < q.1 ∧ p.2 = q.2) ∨ (d = 1 ∧ p.1 = q.1 ∧ p.2 < q.2) ∨
  (d = 2 ∧ q.1 < p.1 ∧ p.2 = q.2) ∨ (d = 3 ∧ p.1 = q.1 ∧ q.2 < p.2)

private def segment (p q r : Point) :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2 ∧ r ≠ p

private theorem directed.line (h : directed p q d) :
    ∃ (f : ℕ → Point) (m : ℕ), f 0 = p ∧ f (m + 1) = q ∧
      (∀ j ≤ m, IsStep (f j) (f (j + 1)) d) ∧
      (∀ i j, i < j → j ≤ m → f (i + 1) ≠ f (j + 1)) ∧
      ∀ j ≤ m, segment p q (f (j + 1)) := by
  rcases h with ⟨rfl, h, g⟩ | ⟨rfl, h, g⟩ | ⟨rfl, h, g⟩ | ⟨rfl, h, g⟩
  · refine ⟨fun i => (p.1 + i, p.2), q.1 - p.1 - 1, rfl, ?_, ?_, ?_, ?_⟩
    all_goals intros; simp [IsStep, segment, Prod.ext_iff]
    all_goals omega
  · refine ⟨fun i => (p.1, p.2 + i), q.2 - p.2 - 1, rfl, ?_, ?_, ?_, ?_⟩
    all_goals intros; simp [IsStep, segment, Prod.ext_iff]
    all_goals omega
  · refine ⟨fun i => (p.1 - i, p.2), p.1 - q.1 - 1, rfl, ?_, ?_, ?_, ?_⟩
    all_goals intros; simp [IsStep, segment, Prod.ext_iff]
    all_goals omega
  · refine ⟨fun i => (p.1, p.2 - i), p.2 - q.2 - 1, rfl, ?_, ?_, ?_, ?_⟩
    all_goals intros; simp [IsStep, segment, Prod.ext_iff]
    all_goals omega

private theorem Trip.prepend (t : Trip I q e b G B) (dir : directed p q d)
    (span : ∀ x, segment p q x → vacant I x ∧ A x ∧ ¬B x) (inc : ∀ x, B x → A x) :
    Trip I p d (b + if d = e then 0 else 1) G A := by
  obtain ⟨f, m, rfl, rfl, step, inj, hs⟩ := dir.line
  have hd : d < 4 := by unfold directed at dir; omega
  exact Trip.run f m t hd step inj (fun _ h => (span _ (hs _ h)).1)
    (fun _ h => (span _ (hs _ h)).2.1) (fun _ h => (span _ (hs _ h)).2.2) inc

private def background (n : ℕ) (cs : List Clause) (p : Point) :=
  live n cs p ∧ ¬isBulb n p ∧ ¬isLamp n cs p

private theorem background.fire_eq (h : background n cs p) :
    fire n cs p = (p, arrow n cs p, false, 0) := by
  rw [fire, ite_eq_right h.2.1, ite_eq_right h.2.2]

private theorem Ordered.vacant_of_rail (o : Ordered n cs) {p : Point} (h : rail n cs p) :
    vacant (board n cs) p := by
  obtain ⟨L, hl, hp⟩ := h
  have := o.line_bounds hl hp
  exact vacant_board.mpr ⟨by unfold inGrid; omega, Or.inl ⟨L, hl, hp⟩⟩

private theorem off_row {p : Point} (hg : inGrid n p) (h : ¬rail n cs p)
    (hx : p.1 % 16 ≤ 1) (hy : p.2 % 16 = 1 ∨ p.2 % 16 = 15) :
    background n cs p ∧ (fire n cs p).2.1 = if p.2 % 16 = 1 then 1 else 3 := by
  have hb : background n cs p := by
    refine ⟨⟨hg, ?_⟩, ?_, ?_⟩
    · rintro (he | ⟨hx', _⟩ | ⟨hx', _⟩)
      · exact h he
      · unfold acrossX at hx'; omega
      · simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at hx'; omega
    · rintro ⟨j, _, hj⟩
      simp only [bulb, source, Prod.ext_iff] at hj
      omega
    · rintro ⟨C, _, hc⟩
      simp only [lamp, source, Prod.ext_iff] at hc
      omega
  refine ⟨hb, ?_⟩
  rw [hb.fire_eq]
  have hring : ¬ring (p.1 % 16) (p.2 % 16) := by unfold ring; omega
  simp only [arrow, ite_eq_right hring, filler]
  split_ifs <;> omega

private def cap (n j : ℕ) (b : Bool) : Point := (16 * trunkX j, 16 * pageY n (!b) 7)
private def varEnd (n j : ℕ) (b : Bool) := outward (cap n j b) (!b)

private theorem Ordered.var_end (o : Ordered n cs) {j : ℕ} (hj : j < n) (b : Bool) :
    background n cs (varEnd n j b) ∧ (fire n cs (varEnd n j b)).2.1 = towards b := by
  have hs : 16 ≤ spine n := by unfold spine; omega
  have hg : inGrid n (varEnd n j b) := by
    cases b <;> simp [inGrid, varEnd, outward, cap, width, trunkX, height, pageY] <;> omega
  have hx : (varEnd n j b).1 = 16 * trunkX j := rfl
  have hy : (varEnd n j b).2 % 16 = 1 ∨ (varEnd n j b).2 % 16 = 15 := by
    cases b <;> simp [varEnd, cap, outward, pageY]
    omega
  have he : ¬rail n cs (varEnd n j b) := by
    rintro ⟨L, hl, hp⟩
    rcases hl with ⟨i, _, rfl⟩ | ⟨C, hc, rfl | ⟨k, hk, rfl | rfl⟩⟩
    · cases b <;> simp [onLine, pole, varEnd, cap, outward, pageY] at hp
      omega
    · have := on_bar.mp hp
      omega
    · have hu := (on_leg.mp hp).1
      have := (o.1 _ hc).2 _ hk
      unfold trunkX at hx
      unfold legX at hu
      omega
    · have := on_arm.mp hp
      omega
  obtain ⟨hb, ha⟩ := off_row hg he (by omega) hy
  refine ⟨hb, ?_⟩
  rw [ha]
  cases b <;> simp [towards, varEnd, cap, outward, pageY]
  omega

private theorem Ordered.variable_trip (o : Ordered n cs) (s : Picks cs) {j : ℕ} (hj : j < n) :
    Flight n s (bulb n j).1 (varEnd n j (s.bit j)) := by
  let b := s.bit j
  let mid : Point := (16 * trunkX j, 16 * spine n)
  let z := varEnd n j b
  have hy : 16 ≤ spine n := by unfold spine; omega
  have hx : 0 < trunkX j := by unfold trunkX; omega
  obtain ⟨hg, hd⟩ := o.var_end hj b
  have send : fire n cs (bulb n j).1 = bulb n j := by
    have h : isBulb n (bulb n j).1 := ⟨_, List.mem_range.mpr hj, rfl⟩
    rw [fire, ite_eq_left h]; rfl
  have t : Trip (board n cs) (cap n j b) (towards b) 0 (fire n cs z) (fun _ => False) := by
    apply Trip.finish _ _ hg.1.bound
    · change ¬IsStep z (cap n j b) (fire n cs (varEnd n j b)).2.1
      rw [hd]
      unfold z
      cases b <;> simp [varEnd, towards, cap, outward, IsStep, pageY] <;> omega
    · change IsStep (cap n j b) (varEnd n j b) (towards b)
      cases b <;> simp [IsStep, varEnd, cap, outward, towards, pageY]
      omega
    · unfold towards; split <;> decide
  have path : Trip (board n cs) mid (towards b) 0 (fire n cs z) (segment mid (cap n j b)) := by
    have dir : directed mid (cap n j b) (towards b) := by
      cases b <;> simp [directed, towards, mid, cap, pageY]
      omega
    have hw (x : Point) (h : segment mid (cap n j b) x) : onLine (pole n j) x := by
      cases heq : b <;> simp [segment, mid, cap, pageY, onLine, pole, heq] at h ⊢ <;> omega
    simpa only [↓reduceIte, Nat.add_zero] using t.prepend (A := segment mid (cap n j b)) dir
      (fun x h => ⟨o.vacant_of_rail ⟨_, Or.inl ⟨j, hj, rfl⟩, hw x h⟩, h, id⟩) (fun _ h => h.elim)
  refine ⟨hg.1, 1, by rw [send]; exact fun _ => rfl, ?_⟩
  rw [send]
  have hmid : onLine (pole n j) mid := by simp only [mid, onLine, pole]; omega
  have hstep : IsStep (bulb n j).1 mid 0 := by simp [IsStep, mid, bulb, source]; omega
  have ne : ¬segment mid (cap n j b) mid := fun h => h.2.2.2.2 rfl
  have huse (x) (he : x = mid ∨ segment mid (cap n j b) x) : reserve n s x (bulb n j).1 := by
    left; left
    refine ⟨j, hj, rfl, ?_⟩
    change onLine (pole n j) x ∧ lowHalf n b x
    cases eq : b <;>
      simp [mid, cap, pageY, segment, lowHalf, pole, onLine, Prod.ext_iff, eq] at he ⊢ <;> omega
  have had := path.add (A := fun x => reserve n s x (bulb n j).1) hstep (by decide)
    (o.vacant_of_rail ⟨_, Or.inl ⟨j, hj, rfl⟩, hmid⟩) (huse mid (Or.inl rfl)) ne
    (fun x h => huse x (Or.inr h))
  have hd' : 0 ≠ towards b := by unfold towards; split <;> decide
  rw [ite_eq_right hd'] at had
  exact had

private def clauseEnd (n : ℕ) (C : Clause) (k : ℕ) : Point :=
  ((tip n C k).1 + 1, (tip n C k).2)

private theorem Ordered.clause_end (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2) :
    background n cs (clauseEnd n C k) ∧ ¬IsStep (clauseEnd n C k) (tip n C k)
      (fire n cs (clauseEnd n C k)).2.1 := by
  have h := (o.1 _ hc).2 _ hk
  have hv := (tip_on (C := C) (n := n) h.2).1
  have hb := o.line_bounds (Or.inl ⟨_, h.1, rfl⟩) hv
  have hg : inGrid n (clauseEnd n C k) := by unfold inGrid clauseEnd; omega
  have hx : (clauseEnd n C k).1 % 16 = 1 := by
    simp only [clauseEnd, tip, outward, port]; omega
  have hy : (clauseEnd n C k).2 % 16 = 1 ∨ (clauseEnd n C k).2 % 16 = 15 := by
    have := bend_bounds k h.2
    have hs : 16 ≤ spine n := by unfold spine; omega
    cases a : C.1 <;> simp [clauseEnd, tip, outward, port, pageY, a]
    omega
  have he : ¬rail n cs (clauseEnd n C k) := fun hr => by have := hr.grid; omega
  obtain ⟨hl, ha⟩ := off_row hg he hx.le hy
  refine ⟨hl, ?_⟩
  rw [ha]
  intro hstep
  simp only [IsStep, clauseEnd, Prod.ext_iff] at hstep
  by_cases h₀ : (tip n C k).2 % 16 = 1 <;> simp [h₀] at hstep

private def endArea (n : ℕ) (C : Clause) (k : ℕ) (p : Point) :=
  segment (elbow n C k) (port n C.1 k) p ∨ p = tip n C k

private def belowArea (n : ℕ) (C : Clause) (k : ℕ) (p : Point) :=
  segment (socket n C k) (elbow n C k) p ∨ endArea n C k p

private theorem arm_segment {p : Point} (h : segment (elbow n C k) (port n C.1 k) p) :
    onLine (arm n C k) p ∧ p.1 < 16 * legX k := by
  rw [on_arm]
  simp only [segment, elbow, port, ne_eq, Prod.ext_iff, legX_eq] at h ⊢
  omega

private theorem Ordered.end_trip (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2) :
    Trip (board n cs) (elbow n C k) 2 2 (fire n cs (clauseEnd n C k)) (endArea n C k) := by
  obtain ⟨h, hdot⟩ := o.clause_end hc hk
  have last : Trip (board n cs) (tip n C k) 0 0 (fire n cs (clauseEnd n C k)) (fun _ => False) :=
    Trip.finish (Or.inl ⟨rfl, rfl⟩) (by decide) h.1.bound hdot
  have h₁ := (o.1 _ hc).2 _ hk
  have hs : 16 ≤ spine n := by unfold spine; omega
  have := bend_bounds k h₁.2
  have step : IsStep (port n C.1 k) (tip n C k) (towards (!C.1)) := by
    cases he : C.1 <;> simp [towards, IsStep, tip, outward, port, pageY, he]
    omega
  have vac := o.vacant_of_rail (p := tip n C k) ⟨pole n (k / 4), Or.inl ⟨_, h₁.1, rfl⟩,
    (tip_on h₁.2).1⟩
  have t : Trip (board n cs) (port n C.1 k) (towards (!C.1)) 1
      (fire n cs (clauseEnd n C k)) (fun p => p = tip n C k) := by
    have hd : towards (!C.1) ≠ 0 := by unfold towards; split <;> decide
    have ha := last.add (A := fun p => p = tip n C k) step (by unfold towards; split <;> decide)
      vac rfl id (fun _ he => he.elim)
    rwa [ite_eq_right hd] at ha
  have dir : directed (elbow n C k) (port n C.1 k) 2 := by
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp only [elbow, port, legX_eq]; omega, rfl⟩))
  have he : 2 ≠ towards (!C.1) := by unfold towards; split <;> decide
  have hu (x) (hx : segment (elbow n C k) (port n C.1 k) x) :
      vacant (board n cs) x ∧ endArea n C k x ∧ x ≠ tip n C k := by
    have hline := (arm_segment hx).1
    refine ⟨o.vacant_of_rail ⟨_, Or.inr ⟨C, hc, Or.inr ⟨k, hk, Or.inr rfl⟩⟩, hline⟩, Or.inl hx, ?_⟩
    intro heq
    have hm := (on_arm.mp hline).2.2
    rw [heq] at hm
    have ht := (tip_on (n := n) (C := C) h₁.2).2
    omega
  have hb := t.prepend (A := endArea n C k) dir hu (fun _ h => Or.inr h)
  rwa [ite_eq_right he] at hb

private theorem Ordered.leg_trip (o : Ordered n cs) (hc : C ∈ cs) (hk : k ∈ C.2) :
    Trip (board n cs) (socket n C k) (towards C.1) 3 (fire n cs (clauseEnd n C k))
      (belowArea n C k) := by
  have := o.level_bound hc
  have := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have dir : directed (socket n C k) (elbow n C k) (towards C.1) := by
    cases he : C.1 <;> simp [socket, elbow, directed, towards, pageY, he] <;> omega
  have hu (x) (hx : segment (socket n C k) (elbow n C k) x) :
      vacant (board n cs) x ∧ belowArea n C k x ∧ ¬endArea n C k x := by
    have hline : onLine (leg n C k) x := by
      rw [on_leg]
      simp only [segment, socket, elbow] at hx
      omega
    refine ⟨o.vacant_of_rail ⟨_, Or.inr ⟨C, hc, Or.inr ⟨k, hk, Or.inl rfl⟩⟩, hline⟩, Or.inl hx, ?_⟩
    have hx' := (on_leg.mp hline).1
    rintro (ha | rfl)
    · exact (arm_segment ha).2.ne hx'
    simp only [tip, outward, port, legX_eq] at hx'
    omega
  have hd : towards C.1 ≠ 2 := by unfold towards; split <;> decide
  have t := (o.end_trip hc hk).prepend (A := belowArea n C k) dir hu (fun _ h => Or.inr h)
  rwa [ite_eq_right hd] at t

private theorem Ordered.clause_trip (o : Ordered n cs) (s : Picks cs) (hc : C ∈ cs) :
    Flight n s (lamp n C).1 (clauseEnd n C (s.legAt C)) := by
  let k := s.legAt C
  have hk : k ∈ C.2 := s.valid _ hc
  have ht := o.level_bound hc
  have hy := bend_bounds k ((o.1 _ hc).2 _ hk).2
  have hL := (o.bounds hc).2.2 _ hk
  have ha : legX (lo C) ≤ legX k ∧ legX k ≤ legX (hi C) ∧ 0 < legX (lo C) := by
    unfold legX; omega
  have dir : directed (lamp n C).1 (socket n C k) 0 := by
    exact Or.inl ⟨rfl, by simp only [lamp, source, socket]; omega, rfl⟩
  have send : fire n cs (lamp n C).1 = lamp n C := by
    have hb : ¬isBulb n (lamp n C).1 := by
      rintro ⟨j, _, h⟩
      simp only [lamp, bulb, source, Prod.ext_iff, pageY] at h
      split at h <;> omega
    have hl : isLamp n cs (lamp n C).1 := ⟨_, hc, rfl⟩
    rw [fire, ite_eq_right hb, ite_eq_left hl]; rfl
  let R (x : Point) := reserve n s x (lamp n C).1
  have hu (x) (hx : segment (lamp n C).1 (socket n C k) x) :
      vacant (board n cs) x ∧ R x ∧ ¬belowArea n C k x := by
    have hline : onLine (bar n C) x := by
      rw [on_bar]
      simp only [segment, lamp, source, socket, Prod.ext_iff, ne_eq] at hx
      omega
    refine ⟨o.vacant_of_rail ⟨_, Or.inr ⟨C, hc, Or.inl rfl⟩, hline⟩,
      Or.inl (Or.inr ⟨C, hc, rfl, Or.inl hline⟩), ?_⟩
    have hx' := (on_bar.mp hline).2.2
    rintro (he | he | rfl)
    · simp only [segment, socket, elbow, ne_eq, Prod.ext_iff] at he
      omega
    · exact o.bar_arm hc hline _ _ (arm_segment he).1
    exact o.bar_pole hc hline _ (tip_on ((o.1 _ hc).2 _ hk).2).1
  have inc (x) (h : belowArea n C k x) : R x := by
    refine Or.inl (Or.inr ⟨C, hc, rfl, Or.inr ?_⟩)
    rcases h with h | h | h
    · left
      change onLine (leg n C k) x
      rw [on_leg]
      simp only [segment, socket, elbow] at h
      omega
    · exact Or.inr (Or.inl (arm_segment h).1)
    exact Or.inr (Or.inr h)
  have hd : 0 ≠ towards C.1 := by unfold towards; split <;> decide
  have t := (o.leg_trip hc hk).prepend (A := R) dir hu inc
  rw [ite_eq_right hd] at t
  refine ⟨(o.clause_end hc hk).1.1, 4, by rw [send]; exact fun _ => rfl, ?_⟩
  rw [send]
  exact t

private def onRing (p : Point) := ring (p.1 % 16) (p.2 % 16)

private def offset (x : ℕ) := (4 - x % 16) + (x % 16 - 12)

private def depth (p : Point) : ℕ := 16 * (offset p.1 + offset p.2) + p.1 % 16

private theorem filler_exists (n : ℕ) (p : Point) : ∃ q, IsStep p q (filler n p) := by
  have hw : 0 < width n := by unfold width; omega
  have hh : 0 < height n := by unfold height spine; omega
  unfold filler
  split_ifs
  · exact ⟨(p.1, p.2 - 1), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))⟩
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨(p.1, p.2 - 1), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega⟩))⟩
  · exact ⟨(p.1 - 1, p.2), Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl⟩))⟩
  · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(p.1 - 1, p.2), Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl⟩))⟩

private theorem filler_step (hg : inGrid n p) (hn : ¬onRing p) (hs : IsStep p q (filler n p)) :
    inGrid n q ∧ q.2 % 16 ≠ 0 ∧ depth q < depth p := by
  simp only [IsStep, Prod.ext_iff, filler, inGrid, onRing, ring, depth, offset] at hs hg hn ⊢
  split_ifs at hs <;> simp at hs <;> omega

private theorem filler_dark (hn : ¬onRing p) (hs : IsStep p q (filler n p))
    (hq : dark n cs q) : dark n cs p := by
  simp only [IsStep, filler, Prod.ext_iff, onRing, ring] at hn hs
  rcases hq with ⟨L, hl, h⟩ | ⟨h, hd⟩ | ⟨h, hd⟩
  · left
    refine ⟨L, hl, ?_⟩
    unfold onLine at h ⊢
    split_ifs at hs <;> simp at hs <;> omega
  · right; left
    unfold acrossX at h ⊢
    have he : (p.1 + 3) / 16 = (q.1 + 3) / 16 ∧ p.2 = q.2 ∧
        (p.1 % 16 ≤ 3 ∨ 13 ≤ p.1 % 16) := by split_ifs at hs <;> simp at hs <;> omega
    rw [he.1, he.2.1]
    exact ⟨⟨h.1, he.2.2⟩, hd⟩
  · right; right
    simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at h ⊢
    have he : (p.2 + 3) / 16 = (q.2 + 3) / 16 ∧ p.1 = q.1 ∧
        (p.2 % 16 ≤ 3 ∨ 13 ≤ p.2 % 16) := by split_ifs at hs <;> simp at hs <;> omega
    rw [he.1, he.2.1]
    exact ⟨⟨h.1, he.2.2⟩, hd⟩

private theorem ring_clear (hg : inGrid n p) (h : onRing p) : background n cs p := by
  unfold onRing ring at h
  refine ⟨⟨hg, ?_⟩, ?_, ?_⟩
  · rintro (hr | ⟨hd, _⟩ | ⟨hd, _⟩)
    · have := hr.grid
      omega
    · unfold acrossX at hd; omega
    · simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at hd; omega
  · rintro ⟨j, _, he⟩
    simp only [source, bulb, Prod.ext_iff] at he; omega
  · rintro ⟨C, _, he⟩
    simp only [source, lamp, Prod.ext_iff] at he; omega

private theorem filler_background (h : background n cs p) (hn : ¬onRing p)
    (hs : IsStep p q (filler n p)) : background n cs q := by
  obtain ⟨hg, hy, _⟩ := filler_step h.1.1 hn hs
  refine ⟨⟨hg, fun hd => h.1.2 (filler_dark hn hs hd)⟩, ?_, ?_⟩
  · rintro ⟨j, _, he⟩
    simp only [source, bulb, Prod.ext_iff] at he; omega
  · rintro ⟨C, _, he⟩
    simp only [source, lamp, Prod.ext_iff] at he; omega

private theorem ring_leaves (h : onRing p) (hs : IsStep p q (arrow n cs p)) :
    onRing q ∨ dark n cs q := by
  change ring (p.1 % 16) (p.2 % 16) at h
  simp only [arrow, ite_eq_left h] at hs
  split_ifs at hs with hu hr hd hl
  · simp only [IsStep, Prod.ext_iff] at hs
    right; right; right
    have hq : q.1 / 16 = p.1 / 16 ∧ (q.2 + 3) / 16 = p.2 / 16 + 1 := by omega
    rw [hq.1, hq.2]
    exact ⟨by simp only [acrossX, Prod.fst_swap, Prod.snd_swap]; omega, hu.2.2⟩
  · simp only [IsStep, Prod.ext_iff] at hs
    right; right; left
    have hq : (q.1 + 3) / 16 = p.1 / 16 + 1 ∧ q.2 / 16 = p.2 / 16 := by omega
    rw [hq.1, hq.2]
    exact ⟨by unfold acrossX; omega, hr.2.2⟩
  · simp only [IsStep, Prod.ext_iff] at hs
    right; right; right
    have hq : q.1 / 16 = p.1 / 16 ∧ (q.2 + 3) / 16 = p.2 / 16 := by omega
    rw [hq.1, hq.2]
    exact ⟨by simp only [acrossX, Prod.fst_swap, Prod.snd_swap]; omega, hd.2.2⟩
  · simp only [IsStep, Prod.ext_iff] at hs
    right; right; left
    have hq : (q.1 + 3) / 16 = p.1 / 16 ∧ q.2 / 16 = p.2 / 16 := by omega
    rw [hq.1, hq.2]
    exact ⟨by unfold acrossX; omega, hl.2.2⟩
  left
  simp only [onRing, ring, clockwise, IsStep, Prod.ext_iff] at hs h ⊢
  split_ifs at hs <;> simp at hs <;> omega

private theorem filler_flight (s : Picks cs) (h : background n cs p) (hn : ¬onRing p)
    (hs : IsStep p q (filler n p)) : Flight n s p q := by
  have hq := filler_background h hn hs
  have hdot : ¬IsStep q p (fire n cs q).2.1 := by
    rw [hq.fire_eq]
    intro hr
    change IsStep q p (arrow n cs q) at hr
    by_cases hk : onRing q
    · exact (ring_leaves hk hr).elim hn h.1.2
    have h₁ := (filler_step h.1.1 hn hs).2.2
    change ¬ring (q.1 % 16) (q.2 % 16) at hk
    simp only [arrow, ite_eq_right hk] at hr
    exact (Nat.lt_asymm h₁) (filler_step hq.1.1 hk hr).2.2
  have he : (fire n cs p).2.1 = filler n p := by
    rw [h.fire_eq]
    change ¬ring (p.1 % 16) (p.2 % 16) at hn
    simp only [arrow, ite_eq_right hn]
  refine ⟨hq.1, 0, by simp [h.fire_eq], ?_⟩
  have hb := (board_wellFormed.2.2.1 _ h.1.mem).2.2.1
  apply Trip.finish _ hb hq.1.bound hdot
  rw [he]
  exact hs

/-! ### Room rings and the exits between them -/

private abbrev Cell (n : ℕ) := Room (width n) (height n)

private def site (a : Cell n) (u v : ℕ) : Point :=
  (16 * a.1.val + u, 16 * a.2.val + v)

private def loopX (t : ℕ) : ℕ :=
  if t < 8 then 4 + t else if t < 16 then 12 else if t < 24 then 28 - t else 4

private def loopY (t : ℕ) : ℕ :=
  if t < 8 then 12 else if t < 16 then 20 - t else if t < 24 then 4 else t - 20

private def rim (a : Cell n) (t : ℕ) := site a (loopX t) (loopY t)

private theorem loop_ring {t : ℕ} (ht : t ≤ 32) : ring (loopX t) (loopY t) := by
  unfold ring loopX loopY
  split_ifs <;> omega

private theorem loop_unique {i j : ℕ} (hi : i < 32) (hj : j < 32)
    (hx : loopX i = loopX j) (hy : loopY i = loopY j) : i = j := by
  unfold loopX at hx
  unfold loopY at hy
  split_ifs at hx hy <;> omega

private theorem rim_on {t : ℕ} (a : Cell n) (ht : t ≤ 32) : onRing (rim a t) := by
  have h := loop_ring ht
  simp only [onRing, rim, site, ring] at h ⊢
  omega

private theorem rim_bg {t : ℕ} (a : Cell n) (ht : t ≤ 32) : background n cs (rim a t) := by
  have h := loop_ring ht
  have hx := a.1.isLt
  have hy := a.2.isLt
  apply ring_clear _ (rim_on _ ht)
  simp only [inGrid, rim, site, ring] at h ⊢
  omega

private theorem rim_unique {i j : ℕ} {a b : Cell n} (hi : i < 32) (hj : j < 32)
    (h : rim a i = rim b j) : a = b ∧ i = j := by
  have h₁ := loop_ring hi.le
  have h₂ := loop_ring hj.le
  simp only [rim, site, ring, Prod.ext_iff] at h₁ h₂ h
  have hab : a = b := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨hab, loop_unique hi hj (by omega) (by omega)⟩

private theorem onRing.index (hg : inGrid n p) (h : onRing p) :
    ∃ (a : Cell n) (i : ℕ), i < 32 ∧ p = rim a i := by
  unfold inGrid at hg
  unfold onRing ring at h
  have hx : p.1 / 16 < width n := by omega
  have hy : p.2 / 16 < height n := by omega
  refine ⟨(⟨_, hx⟩, ⟨_, hy⟩), ?_⟩
  by_cases hu : p.2 % 16 = 12 ∧ p.1 % 16 < 12
  · refine ⟨p.1 % 16 - 4, by omega, ?_⟩
    simp only [rim, site, loopX, loopY, Prod.ext_iff]; split_ifs <;> omega
  by_cases hv : p.1 % 16 = 12 ∧ 4 < p.2 % 16
  · refine ⟨20 - p.2 % 16, by omega, ?_⟩
    simp only [rim, site, loopX, loopY, Prod.ext_iff]; split_ifs <;> omega
  by_cases hw : p.2 % 16 = 4 ∧ 4 < p.1 % 16
  · refine ⟨28 - p.1 % 16, by omega, ?_⟩
    simp only [rim, site, loopX, loopY, Prod.ext_iff]; split_ifs <;> omega
  refine ⟨20 + p.2 % 16, by omega, ?_⟩
  simp only [rim, site, loopX, loopY, Prod.ext_iff]; split_ifs <;> omega

private def chosenExit (a b : Cell n) : ℕ :=
  if a.2.val < b.2.val then 2 else if a.1.val < b.1.val then 10 else
    if b.2.val < a.2.val then 18 else if b.1.val < a.1.val then 26 else 32

private def around (n : ℕ) (cs : List Clause) (a : Cell n) (i : ℕ) (q : Point) :=
  q = rim a (i + 1) ∨ (background n cs q ∧ ¬onRing q ∧ IsStep q (rim a (i + 1)) (filler n q))

private def transit (n : ℕ) (cs : List Clause) (a b : Cell n) (i : ℕ) (q : Point) :=
  (i = chosenExit a b → ∃ j ≤ 32, q = rim b j) ∧
  (i ≠ chosenExit a b → around n cs a i q)

private theorem ring_cycle (f : ℕ → Prop) (k : ℕ) (close : f 32 = f 0)
    (step : ∀ i < 32, i ≠ k → f i = f (i + 1)) : ∀ i ≤ 32, f i = f 0 := by
  have lo (i : ℕ) (hi : i ≤ k) (hb : i ≤ 32) : f i = f 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i (by omega) (by omega)).symm.trans (ih (by omega) (by omega))
  have hi (j : ℕ) (hj : k < 32 - j) : f (32 - j) = f 0 := by
    induction j with
    | zero => exact close
    | succ j ih =>
      rw [step _ (by omega) (by omega), show 32 - (j + 1) + 1 = 32 - j by omega]
      exact ih (by omega)
  intro i hb
  by_cases h : i ≤ k
  · exact lo i h hb
  simpa only [Nat.sub_sub_self hb] using hi (32 - i) (by omega)

private theorem rim_clock (a : Cell n) {i : ℕ} (hi : i < 32) :
    IsStep (rim a i) (rim a (i + 1)) (clockwise ((rim a i).1 % 16) ((rim a i).2 % 16)) ∧
    ¬IsStep (rim a (i + 1)) (rim a i)
      (clockwise ((rim a (i + 1)).1 % 16) ((rim a (i + 1)).2 % 16)) := by
  have coords {t : ℕ} (ht : t ≤ 32) :
      (rim a t).1 % 16 = loopX t ∧ (rim a t).2 % 16 = loopY t := by
    have := loop_ring ht
    simp only [rim, site, ring] at *
    omega
  rw [(coords hi.le).1, (coords hi.le).2, (coords hi).1, (coords hi).2]
  have localStep : ∀ j ∈ List.range 32,
      IsStep (loopX j, loopY j) (loopX (j + 1), loopY (j + 1)) (clockwise (loopX j) (loopY j)) ∧
      ¬IsStep (loopX (j + 1), loopY (j + 1)) (loopX j, loopY j)
        (clockwise (loopX (j + 1)) (loopY (j + 1))) := by unfold IsStep; decide +kernel
  have tr (u v x y d : ℕ) : IsStep (site a u v) (site a x y) d ↔ IsStep (u, v) (x, y) d := by
    simp only [site, IsStep, Prod.ext_iff]
    omega
  rw [rim, rim, tr, tr]
  exact localStep i (List.mem_range.mpr hi)

private theorem step_unique (h₁ : IsStep p q d) (h₂ : IsStep p r d) : q = r := by
  simp only [IsStep, Prod.ext_iff] at h₁ h₂ ⊢
  omega

private theorem simple_flight (s : Picks cs) (hp : background n cs p) (hq : background n cs q)
    (hs : IsStep p q (arrow n cs p)) (hd : ¬IsStep q p (arrow n cs q)) : Flight n s p q := by
  refine ⟨hq.1, 0, by simp [hp.fire_eq], ?_⟩
  have hb := (board_wellFormed.2.2.1 _ hp.1.mem).2.2.1
  apply Trip.finish _ hb hq.1.bound
  · rw [hq.fire_eq]; exact hd
  · rw [hp.fire_eq]; exact hs

private theorem clockwise_flight (s : Picks cs) (a : Cell n) {i : ℕ} (hi : i < 32)
    (h : arrow n cs (rim a i) = clockwise ((rim a i).1 % 16) ((rim a i).2 % 16)) :
    Flight n s (rim a i) (rim a (i + 1)) := by
  obtain ⟨hs, hd⟩ := rim_clock a hi
  refine simple_flight s (rim_bg _ hi.le) (rim_bg _ hi) (h.symm ▸ hs) ?_
  have hr := rim_on a hi.le
  have ht := rim_on a hi
  generalize rim a i = p at hd hr ⊢
  generalize rim a (i + 1) = q at hd ht ⊢
  change ring (q.1 % 16) (q.2 % 16) at ht
  simp only [arrow, ite_eq_left ht]
  intro hb
  simp only [IsStep, Prod.ext_iff, onRing, ring] at hb hd hr
  split_ifs at hb <;> first | exact hd hb | (simp at hb; omega)

private theorem switch_bg (hg : inGrid n p) (h₁ : p.1 % 16 = 7 ∨ p.1 % 16 = 9 ∨
    p.2 % 16 = 7 ∨ p.2 % 16 = 9) (h₂ : p.1 % 16 = 3 ∨ p.1 % 16 = 13 ∨
    p.2 % 16 = 3 ∨ p.2 % 16 = 13) : background n cs p ∧ ¬onRing p := by
  refine ⟨⟨⟨hg, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · have := h.grid; omega
    · unfold acrossX at h; omega
    · simp only [acrossX, Prod.fst_swap, Prod.snd_swap] at h; omega
  · rintro ⟨j, _, he⟩
    simp only [bulb, source, Prod.ext_iff] at he; omega
  · rintro ⟨C, _, he⟩
    simp only [lamp, source, Prod.ext_iff] at he; omega
  unfold onRing ring; omega

private theorem switch_turn (s : Picks cs) (a : Cell n) {i : ℕ} (hi : i < 32)
    {x z : Point} (hs : IsStep (rim a i) x (arrow n cs (rim a i))) (hg : inGrid n x)
    (hx : ¬rail n cs x) (hR : ¬onRing x) (ho : rim a i = launchX x ∧ acrossX x ∨
      rim a i = launchY x ∧ acrossX x.swap)
    (hb : background n cs z ∧ ¬onRing z) (he : IsStep x z d) (hd : d < 4)
    (hz : IsStep z (rim a (i + 1)) (filler n z)) :
    ∃ q, around n cs a i q ∧ Flight n s (rim a i) q := by
  have hw := ring_leaves (rim_on a hi.le) hs
  have hq := rim_bg (cs := cs) a hi.le
  have hn := rim_on a hi
  have nd : ¬IsStep z x (fire n cs z).2.1 := by
    rw [hb.1.fire_eq]
    have hnz : ¬ring (z.1 % 16) (z.2 % 16) := hb.2
    simp only [arrow, ite_eq_right hnz]
    intro h
    exact hR ((step_unique hz h) ▸ hn)
  have t : Trip (board n cs) x d 0 (fire n cs z) (fun _ => False) :=
    Trip.finish he hd hb.1.1.bound nd
  have hr : reserve n s x (rim a i) := by
    right
    rcases ho with h | h
    · exact Or.inl ⟨h.2, h.1, fun he => (hx he).elim⟩
    exact Or.inr ⟨h.2, h.1, hx⟩
  have hlt := (board_wellFormed.2.2.1 _ hq.1.mem).2.2.1
  have hdir : IsStep (rim a i) x (fire n cs (rim a i)).2.1 := by rw [hq.fire_eq]; exact hs
  exact ⟨z, Or.inr ⟨hb.1, hb.2, hz⟩, hb.1.1, _, by simp [hq.fire_eq],
    t.add (A := fun p => reserve n s p (rim a i)) hdir hlt
      (vacant_board.mpr ⟨hg, hw.resolve_left hR⟩) hr id (fun _ he => he.elim)⟩

open Classical in
private theorem site_arrow (a : Cell n) {u v : ℕ} (hu : u < 16) (hv : v < 16)
    (h : ring u v) : arrow n cs (site a u v) =
    if u = 6 ∧ v = 12 ∧ doorY n cs a.1 (a.2.val + 1) then 1 else
    if u = 12 ∧ v = 10 ∧ doorX n cs (a.1.val + 1) a.2 then 0 else
    if u = 10 ∧ v = 4 ∧ doorY n cs a.1 a.2 then 3 else
    if u = 4 ∧ v = 6 ∧ doorX n cs a.1 a.2 then 2 else clockwise u v := by
  simp only [arrow, site, ite_eq_left h, show (16 * a.1.val + u) % 16 = u by omega,
    show (16 * a.2.val + v) % 16 = v by omega, show (16 * a.1.val + u) / 16 = a.1.val by omega,
    show (16 * a.2.val + v) / 16 = a.2.val by omega]

private theorem switch_index (a : Cell n) {i : ℕ} (hi : i < 32)
    (h : arrow n cs (rim a i) ≠ clockwise ((rim a i).1 % 16) ((rim a i).2 % 16)) :
    (i = 2 ∧ arrow n cs (rim a i) = 1) ∨ (i = 10 ∧ arrow n cs (rim a i) = 0) ∨
    (i = 18 ∧ arrow n cs (rim a i) = 3) ∨ (i = 26 ∧ arrow n cs (rim a i) = 2) := by
  classical
  have hl := loop_ring hi.le
  have hx : loopX i < 16 := by unfold ring at hl; omega
  have hy : loopY i < 16 := by unfold ring at hl; omega
  have whereAt : ∀ j ∈ List.range 32,
      (loopX j = 6 → loopY j = 12 → j = 2) ∧ (loopX j = 12 → loopY j = 10 → j = 10) ∧
      (loopX j = 10 → loopY j = 4 → j = 18) ∧ (loopX j = 4 → loopY j = 6 → j = 26) := by
    decide +kernel
  obtain ⟨hn, he, hs, hw⟩ := whereAt i (List.mem_range.mpr hi)
  have h₁ : (rim a i).1 % 16 = loopX i := by simp only [rim, site]; omega
  have h₂ : (rim a i).2 % 16 = loopY i := by simp only [rim, site]; omega
  rw [h₁, h₂] at h
  rw [rim, site_arrow a hx hy hl] at h ⊢
  split_ifs at h ⊢ <;> grind

private theorem around_flight (s : Picks cs) (a : Cell n) {i : ℕ} (hi : i < 32) :
    ∃ q, around n cs a i q ∧ Flight n s (rim a i) q := by
  by_cases hc : arrow n cs (rim a i) = clockwise ((rim a i).1 % 16) ((rim a i).2 % 16)
  · exact ⟨_, Or.inl rfl, clockwise_flight s a hi hc⟩
  have hx := a.1.isLt
  have hy := a.2.isLt
  rcases switch_index a hi hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · apply switch_turn s a hi (x := site a 6 13) (z := site a 7 13) (d := 0)
    · rw [h]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · simp only [site, inGrid]; omega
    · intro hr; have := hr.grid; simp only [site] at this; omega
    · simp only [onRing, site, ring]; omega
    · right
      simp [rim, loopX, loopY, site, launchY, acrossX, Prod.ext_iff, Nat.add_mod]
      omega
    · apply switch_bg <;> simp only [site, inGrid] <;> omega
    · exact Or.inl ⟨rfl, rfl⟩
    · decide
    · change IsStep (site a 7 13) (site a 7 12) _
      simp [filler, site, IsStep, Prod.ext_iff, Nat.add_mod]
  · apply switch_turn s a hi (x := site a 13 10) (z := site a 13 9) (d := 3)
    · rw [h]; exact Or.inl ⟨rfl, rfl⟩
    · simp only [site, inGrid]; omega
    · intro hr; have := hr.grid; simp only [site] at this; omega
    · simp only [onRing, site, ring]; omega
    · left
      simp [rim, loopX, loopY, site, launchX, acrossX, Prod.ext_iff, Nat.add_mod]
      omega
    · apply switch_bg <;> simp only [site, inGrid] <;> omega
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · decide
    · change IsStep (site a 13 9) (site a 12 9) _
      simp [filler, site, IsStep, Prod.ext_iff, Nat.add_mod]
      omega
  · apply switch_turn s a hi (x := site a 10 3) (z := site a 9 3) (d := 2)
    · rw [h]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · simp only [site, inGrid]; omega
    · intro hr; have := hr.grid; simp only [site] at this; omega
    · simp only [onRing, site, ring]; omega
    · right
      simp [rim, loopX, loopY, site, launchY, acrossX, Prod.ext_iff, Nat.add_mod]
      omega
    · apply switch_bg <;> simp only [site, inGrid] <;> omega
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · decide
    · change IsStep (site a 9 3) (site a 9 4) _
      simp [filler, site, IsStep, Prod.ext_iff, Nat.add_mod]
      omega
  · apply switch_turn s a hi (x := site a 3 6) (z := site a 3 7) (d := 1)
    · rw [h]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · simp only [site, inGrid]; omega
    · intro hr; have := hr.grid; simp only [site] at this; omega
    · simp only [onRing, site, ring]; omega
    · left
      simp [rim, loopX, loopY, site, launchX, acrossX, Prod.ext_iff, Nat.add_mod]
      omega
    · apply switch_bg <;> simp only [site, inGrid] <;> omega
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · decide
    · change IsStep (site a 3 7) (site a 4 7) _
      simp [filler, site, IsStep, Prod.ext_iff, Nat.add_mod]
      split_ifs <;> omega

private theorem cross_lane (s : Picks cs) (hp : background n cs p) (hq : background n cs q)
    (hb : ¬IsStep q r (arrow n cs q)) (ht : IsStep r q d) (hdir : arrow n cs p = d)
    (hd : directed p r d) (hl : ∀ x, segment p r x → vacant (board n cs) x ∧
      passage n cs s.legAt x p) : Flight n s p q := by
  have hlt := (board_wellFormed.2.2.1 _ hp.1.mem).2.2.1
  rw [hp.fire_eq] at hlt
  change arrow n cs p < 4 at hlt
  rw [hdir] at hlt
  have t : Trip (board n cs) r d 0 (fire n cs q) (fun _ => False) := by
    apply Trip.finish ht hlt hq.1.bound
    rw [hq.fire_eq]
    exact hb
  have h := t.prepend (A := fun x => reserve n s x p) hd
    (fun x hx => ⟨(hl _ hx).1, Or.inr (hl _ hx).2, id⟩) (fun _ he => he.elim)
  refine ⟨hq.1, 0, by simp [hp.fire_eq], ?_⟩
  rw [hp.fire_eq]
  change Trip _ p (arrow n cs p) _ _ _
  rw [hdir]
  simpa only [↓reduceIte] using h

private theorem pass_x {s : Choice} {x y : ℕ} (h : doorX n cs x y)
    (hw : ¬wall n cs s (x, y) (x, y + 1)) (hx : p.1 ≤ 16 * x + 3 ∧ 16 * x ≤ p.1 + 3)
    (hy : p.2 = 16 * y + 6 ∨ p.2 = 16 * y + 10) :
    vacant (board n cs) p ∧ passage n cs s p (launchX p) := by
  have hc : acrossX p := by unfold acrossX; omega
  have he : (p.1 + 3) / 16 = x ∧ p.2 / 16 = y := by omega
  have hg : inGrid n p := by unfold inGrid; unfold doorX at h; omega
  refine ⟨vacant_board.mpr ⟨hg, Or.inr (Or.inl ⟨hc, by rw [he.1, he.2]; exact h⟩)⟩,
    Or.inl ⟨hc, rfl, ?_⟩⟩
  intro hr
  have hx' : p.1 = 16 * x := by have := hr.grid; omega
  rw [he.2, show p.1 / 16 = x by omega]
  by_contra hcut
  apply hw
  obtain ⟨L, hl, hL⟩ := hr
  refine Or.inl (Or.inr ⟨rfl, ⟨L, hl, ?_⟩, hcut⟩)
  simp only [onLine] at hL ⊢
  omega

private theorem pass_y {s : Choice} {x y : ℕ} (h : doorY n cs x y)
    (hx : p.1 = 16 * x + 6 ∨ p.1 = 16 * x + 10) (hy : p.2 ≤ 16 * y + 3 ∧ 16 * y ≤ p.2 + 3) :
    vacant (board n cs) p ∧ passage n cs s p (launchY p) := by
  have hc : acrossX p.swap := by simp only [acrossX, Prod.fst_swap, Prod.snd_swap]; omega
  have he : p.1 / 16 = x ∧ (p.2 + 3) / 16 = y := by omega
  have hg : inGrid n p := by unfold inGrid; unfold doorY at h; omega
  refine ⟨vacant_board.mpr ⟨hg, Or.inr (Or.inr ⟨hc, by rw [he.1, he.2]; exact h⟩)⟩,
    Or.inr ⟨hc, rfl, ?_⟩⟩
  intro hr
  have hy' : p.2 = 16 * y := by have := hr.grid; omega
  obtain ⟨L, hl, hL⟩ := hr
  apply h.2.2.2
  refine ⟨L, hl, ?_⟩
  simp only [onLine] at hL ⊢
  omega

private theorem horizontal_cross (s : Picks cs) (a b : Cell n)
    (hx : a.1.val + 1 = b.1.val) (hy : a.2 = b.2)
    (hw : ¬wall n cs s.legAt (b.1.val, a.2.val) (b.1.val, a.2.val + 1)) :
    Flight n s (rim a 10) (rim b 30) ∧ Flight n s (rim b 26) (rim a 14) := by
  classical
  have hd : doorX n cs b.1 a.2 := by
    refine ⟨by omega, b.1.isLt, a.2.isLt, ?_⟩
    by_cases h : rail n cs (16 * b.1.val, 16 * a.2.val + 8)
    · have ht : cut n cs s.legAt b.1 a.2 := by
        by_contra hc
        exact hw (Or.inl (Or.inr ⟨rfl, h, hc⟩))
      obtain ⟨C, hC, k, hk, he, hg, _⟩ := ht
      exact Or.inr ⟨C, hC, k, hk, he, hg⟩
    exact Or.inl h
  have he := congrArg Fin.val hy
  constructor
  · apply cross_lane s (r := site b 3 10) (d := 0)
      (rim_bg a (by decide : 10 ≤ 32)) (rim_bg b (by decide : 30 ≤ 32))
    · change ¬IsStep (site b 4 10) _ (arrow n cs (site b 4 10))
      rw [site_arrow b (by decide) (by decide) (by unfold ring; decide)]
      simp [clockwise, IsStep, site]
    · exact Or.inl ⟨rfl, rfl⟩
    · change arrow n cs (site a 12 10) = 0
      rw [site_arrow a (by decide) (by decide) (by unfold ring; decide)]
      simp [hx, hd]
    · change directed (site a 12 10) _ 0
      exact Or.inl ⟨rfl, by simp only [site]; omega, by simp only [site]; omega⟩
    · intro x h
      change segment (site a 12 10) (site b 3 10) x at h
      simp only [segment, site, ne_eq, Prod.ext_iff] at h
      have hm : launchX x = rim a 10 := by
        change launchX x = site a 12 10
        simp only [launchX, site, Prod.ext_iff, ite_eq_right (show x.2 % 16 ≠ 6 by omega)]
        omega
      rw [← hm]
      exact pass_x hd hw (by omega) (by omega)
  · apply cross_lane s (r := site a 13 6) (d := 2)
      (rim_bg b (by decide : 26 ≤ 32)) (rim_bg a (by decide : 14 ≤ 32))
    · change ¬IsStep (site a 12 6) _ (arrow n cs (site a 12 6))
      rw [site_arrow a (by decide) (by decide) (by unfold ring; decide)]
      simp [clockwise, IsStep, site]
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · change arrow n cs (site b 4 6) = 2
      rw [site_arrow b (by decide) (by decide) (by unfold ring; decide)]
      simp [← hy, hd]
    · change directed (site b 4 6) _ 2
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp only [site]; omega, by simp only [site]; omega⟩))
    · intro x h
      change segment (site b 4 6) (site a 13 6) x at h
      simp only [segment, site, ne_eq, Prod.ext_iff] at h
      have hm : launchX x = rim b 26 := by
        change launchX x = site b 4 6
        simp only [launchX, site, Prod.ext_iff, ite_eq_left (show x.2 % 16 = 6 by omega)]
        omega
      rw [← hm]
      exact pass_x hd hw (by omega) (by omega)

private theorem vertical_cross (s : Picks cs) (a b : Cell n)
    (hy : a.2.val + 1 = b.2.val) (hx : a.1 = b.1)
    (hw : ¬wall n cs s.legAt (a.1.val, b.2.val) (a.1.val + 1, b.2.val)) :
    Flight n s (rim a 2) (rim b 22) ∧ Flight n s (rim b 18) (rim a 6) := by
  classical
  have hd : doorY n cs a.1 b.2 :=
    ⟨a.1.isLt, by omega, b.2.isLt, fun h => hw (Or.inl (Or.inl ⟨rfl, h⟩))⟩
  have he := congrArg Fin.val hx
  constructor
  · apply cross_lane s (r := site b 6 3) (d := 1)
      (rim_bg a (by decide : 2 ≤ 32)) (rim_bg b (by decide : 22 ≤ 32))
    · change ¬IsStep (site b 6 4) _ (arrow n cs (site b 6 4))
      rw [site_arrow b (by decide) (by decide) (by unfold ring; decide)]
      simp [clockwise, IsStep, site]
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · change arrow n cs (site a 6 12) = 1
      rw [site_arrow a (by decide) (by decide) (by unfold ring; decide)]
      simp [hy, hd]
    · change directed (site a 6 12) _ 1
      exact Or.inr (Or.inl ⟨rfl, by simp only [site]; omega, by simp only [site]; omega⟩)
    · intro x h
      change segment (site a 6 12) (site b 6 3) x at h
      simp only [segment, site, ne_eq, Prod.ext_iff] at h
      have hm : launchY x = rim a 2 := by
        change launchY x = site a 6 12
        simp only [launchY, site, Prod.ext_iff, ite_eq_left (show x.1 % 16 = 6 by omega)]
        omega
      rw [← hm]
      exact pass_y hd (by omega) (by omega)
  · apply cross_lane s (r := site a 10 13) (d := 3)
      (rim_bg b (by decide : 18 ≤ 32)) (rim_bg a (by decide : 6 ≤ 32))
    · change ¬IsStep (site a 10 12) _ (arrow n cs (site a 10 12))
      rw [site_arrow a (by decide) (by decide) (by unfold ring; decide)]
      simp [clockwise, IsStep, site]
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · change arrow n cs (site b 10 4) = 3
      rw [site_arrow b (by decide) (by decide) (by unfold ring; decide)]
      simp [← hx, hd]
    · change directed (site b 10 4) _ 3
      exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp only [site]; omega, by simp only [site]; omega⟩))
    · intro x h
      change segment (site b 10 4) (site a 10 13) x at h
      simp only [segment, site, ne_eq, Prod.ext_iff] at h
      have hm : launchY x = rim b 18 := by
        change launchY x = site b 10 4
        simp only [launchY, site, Prod.ext_iff, ite_eq_right (show x.1 % 16 ≠ 6 by omega)]
        omega
      rw [← hm]
      exact pass_y hd (by omega) (by omega)

private theorem parent_cross (s : Picks cs) {a b : Cell n}
    (h : (rooms (width n) (height n) (wall n cs s.legAt)).Adj a b) :
    chosenExit a b < 32 ∧ ∃ j ≤ 32, Flight n s (rim a (chosenExit a b)) (rim b j) := by
  rw [rooms, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (⟨hx, hy, hw⟩ | ⟨hy, hx, hw⟩) | (⟨hx, hy, hw⟩ | ⟨hy, hx, hw⟩)
  · have h₁ : chosenExit a b = 10 := by
      have := congrArg Fin.val hy
      unfold chosenExit
      split_ifs <;> omega
    rw [h₁]
    exact ⟨by decide, 30, by decide, (horizontal_cross s a b hx hy hw).1⟩
  · have h₁ : chosenExit a b = 2 := by unfold chosenExit; split_ifs <;> omega
    rw [h₁]
    exact ⟨by decide, 22, by decide, (vertical_cross s a b hy hx hw).1⟩
  · have h₁ : chosenExit a b = 26 := by
      have := congrArg Fin.val hy
      unfold chosenExit
      split_ifs <;> omega
    rw [h₁]
    exact ⟨by decide, 14, by decide, (horizontal_cross s b a hx hy hw).2⟩
  · have h₁ : chosenExit a b = 18 := by
      have := congrArg Fin.val hx
      unfold chosenExit
      split_ifs <;> omega
    rw [h₁]
    exact ⟨by decide, 6, by decide, (vertical_cross s b a hy hx hw).2⟩

private def follows (n : ℕ) (cs : List Clause) (next : Cell n → Cell n) (p q : Point) : Prop :=
  (¬background n cs p → background n cs q) ∧
  (background n cs p → ¬onRing p → IsStep p q (filler n p)) ∧
  (∀ (a : Cell n) (i : ℕ), i < 32 → p = rim a i → transit n cs a (next a) i q)

private theorem Ordered.install (o : Ordered n cs) (s : Picks cs) (root : Cell n)
    (next : Cell n → Cell n) (nr : next root = root)
    (edge : ∀ a, a ≠ root → (rooms (width n) (height n) (wall n cs s.legAt)).Adj a (next a))
    (p : Point) (h : live n cs p) : ∃ q, follows n cs next p q ∧ Flight n s p q := by
  by_cases hb : background n cs p
  · by_cases hn : onRing p
    · obtain ⟨a, i, hi, rfl⟩ := hn.index h.1
      have use (q) (ht : transit n cs a (next a) i q) : follows n cs next (rim a i) q := by
        refine ⟨fun h => (h hb).elim, fun _ h => (h hn).elim, ?_⟩
        intro b j hj he
        obtain ⟨rfl, rfl⟩ := rim_unique hi hj he
        exact ht
      by_cases he : i = chosenExit a (next a)
      · have ha : a ≠ root := by
          rintro rfl
          rw [nr] at he
          simp [chosenExit] at he
          omega
        obtain ⟨j, hj, hq⟩ := (parent_cross s (edge a ha)).2
        rw [← he] at hq
        exact ⟨_, use _ ⟨fun _ => ⟨j, hj, rfl⟩, fun h => (h he).elim⟩, hq⟩
      · obtain ⟨q, hq, ht⟩ := around_flight s a hi
        exact ⟨q, use q ⟨fun h => (he h).elim, fun _ => hq⟩, ht⟩
    obtain ⟨q, hq⟩ := filler_exists n p
    exact ⟨q, ⟨fun h => (h hb).elim, fun _ _ => hq,
      fun a i hi he => (hn (he.symm ▸ rim_on a hi.le)).elim⟩, filler_flight s hb hn hq⟩
  have use (q) (hq : background n cs q) : follows n cs next p q := by
    refine ⟨fun _ => hq, fun h => (hb h).elim, ?_⟩
    exact fun a i hi he => (hb (he.symm ▸ rim_bg a hi.le)).elim
  by_cases hv : isBulb n p
  · obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_range] at hj
    exact ⟨_, use _ (o.var_end hj _).1, o.variable_trip s hj⟩
  have hl : isLamp n cs p := by by_contra hn; exact hb ⟨h, hv, hn⟩
  obtain ⟨C, hc, rfl⟩ := hl
  exact ⟨_, use _ (o.clause_end hc (s.valid _ hc)).1, o.clause_trip s hc⟩

private theorem Ordered.complete (o : Ordered n cs) (s : Picks cs) :
    HotaruBeamFeasible (board n cs) := by
  let root : Cell n := (⟨0, by unfold width; omega⟩, ⟨0, by unfold height spine; omega⟩)
  obtain ⟨next, nr, edge, inductionRule⟩ := (o.forest s.valid).exits root
  refine o.feasible (s := s) (follows n cs next) (rim root 0) (rim_bg _ (by decide)).1
    (o.install s root next nr edge) ?_
  intro c hr step
  have follow (p : Point) (hp : background n cs p) (hn : ¬onRing p)
      (q : Point) (hs : IsStep p q (filler n p)) : c p = c q := by
    obtain ⟨r, he, ht⟩ := step p hp.1
    rw [step_unique hs (he.2.1 hp hn)]
    exact ht
  have ringEq (a : Cell n) : ∀ i ≤ 32, c (rim a i) = c (rim a 0) := by
    apply ring_cycle (fun i => c (rim a i)) (chosenExit a (next a)) rfl
    intro i hi hk
    obtain ⟨q, he, ht⟩ := step (rim a i) (rim_bg a hi.le).1
    rcases (he.2.2 a i hi rfl).2 hk with rfl | ⟨hb, hn, hs⟩
    · exact ht
    exact ht.trans (follow q hb hn _ hs)
  have allRooms : ∀ a : Cell n, c (rim a 0) := by
    apply inductionRule (fun a => c (rim a 0)) hr
    intro a ha hn
    have hi := (parent_cross s (edge a ha)).1
    let i := chosenExit a (next a)
    obtain ⟨q, he, ht⟩ := step (rim a i) (rim_bg a hi.le).1
    obtain ⟨j, hj, rfl⟩ := (he.2.2 a i hi rfl).1 rfl
    rw [← ringEq a i hi.le, ht, ringEq _ j hj]
    exact hn
  have allBackground (p : Point) (hb : background n cs p) : c p := by
    induction p using WellFounded.induction (measure depth).wf with
    | h p ih =>
      by_cases h : onRing p
      · obtain ⟨a, i, hi, rfl⟩ := h.index hb.1.1
        rw [ringEq _ i hi.le]
        exact allRooms a
      obtain ⟨q, hs⟩ := filler_exists n p
      rw [follow p hb h q hs]
      exact ih q (filler_step hb.1.1 h hs).2.2 (filler_background hb h hs)
  intro p hp
  by_cases hb : background n cs p
  · exact allBackground p hb
  obtain ⟨q, he, ht⟩ := step p hp
  rw [ht]
  exact allBackground q (he.1 hb)

private theorem incidence_complete {m : ℕ} {rs : Rows} {xs : List ℕ}
    (hw : ExactHittingSet.WellFormed (m, rs)) (hx : xs.Nodup)
    (hc : ∀ x, x ∈ xs ↔ x ∈ rs.flatten) (hn : 0 < xs.length)
    (h : ExactHittingSet.ExactHittingSetFeasible (m, rs)) :
    HotaruBeamFeasible (incidenceBoard rs xs) := by
  classical
  obtain ⟨v, hv⟩ := (book_iff rs xs).mpr ((cells_iff hw hx hc hn).mpr h)
  have pick (C : Clause) : ∃ k, C ∈ book rs xs → k ∈ C.2 ∧ v (k / 4) = C.1 := by
    by_cases hC : C ∈ book rs xs
    · obtain ⟨k, hk⟩ := hv C hC
      exact ⟨k, fun _ => hk⟩
    exact ⟨0, fun h => (hC h).elim⟩
  choose f hf using pick
  exact (ordered_book rs xs).complete ⟨v, f, fun C hC => (hf C hC).1, fun C hC => (hf C hC).2⟩

/-! ### Polynomial-time operations on the canonical encodings

Every search in the board generator ranges over an explicit list. In particular, the
number of positions depends on the list of occurrences, never on a binary upper bound.
`Tests` keeps the executable Boolean test separate from the proposition it recognizes.
-/

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

section Encoding

variable {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]

private def Tests (p : X → Prop) : Prop :=
  ∃ f : X → Bool, PolyRaw f ∧ ∀ x, f x = true ↔ p x

variable {P Q : X → Prop} {f g : X → ℕ}

private theorem Tests.dec (h : Tests P) [DecidablePred P] : PolyRaw fun x => decide (P x) := by
  obtain ⟨_, hf, he⟩ := h
  exact hf.congr fun x => Bool.eq_iff_iff.mpr (by rw [he, decide_eq_true_eq])

private theorem Tests.cond (h : Tests P) [DecidablePred P] {u v : X → Y}
    (hu : PolyRaw u) (hv : PolyRaw v) : PolyRaw fun x => if P x then u x else v x := by
  exact (h.dec.ite hu hv).congr fun x => by simp

private theorem Tests.lift (h : Tests P) {u : Y → X} (hu : PolyRaw u) :
    Tests fun y => P (u y) := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hu.comp hf, fun y => he (u y)⟩

private theorem testEq (a : PolyRaw f) (b : PolyRaw g) : Tests fun x => f x = g x :=
  ⟨_, (a.pair b).comp PolyRaw.natEq, fun _ => by simp⟩

private theorem testLt (a : PolyRaw f) (b : PolyRaw g) : Tests fun x => f x < g x :=
  ⟨_, (a.pair b).comp PolyRaw.natLt, fun _ => by simp⟩

private theorem Tests.neg (h : Tests P) : Tests fun x => ¬P x := by
  obtain ⟨_, hf, he⟩ := h
  exact ⟨_, hf.ite (PolyRaw.const false) (PolyRaw.const true), fun x => by simp [← he]⟩

private theorem Tests.both (h : Tests P) (k : Tests Q) : Tests fun x => P x ∧ Q x := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, hd⟩ := k
  exact ⟨_, PolyRaw.boolOp (· && ·) hf hg, fun x => by simp only [Bool.and_eq_true, he, hd]⟩

private theorem Tests.either (h : Tests P) (k : Tests Q) : Tests fun x => P x ∨ Q x := by
  obtain ⟨_, hf, he⟩ := h
  obtain ⟨_, hg, hd⟩ := k
  exact ⟨_, PolyRaw.boolOp (· || ·) hf hg, fun x => by simp only [Bool.or_eq_true, he, hd]⟩

private theorem testLe (a : PolyRaw f) (b : PolyRaw g) : Tests fun x => f x ≤ g x := by
  simpa only [not_lt] using (testLt b a).neg

private theorem rawMod (a : PolyRaw f) (b : PolyRaw g) : PolyRaw fun x => f x % g x :=
  (a.pair b).comp BinaryNatArith.natMod_raw

private theorem rawMin (a : PolyRaw f) (b : PolyRaw g) : PolyRaw fun x => min (f x) (g x) :=
  ((testLe a b).cond a b).congr fun _ => (min_def _ _).symm

private theorem rawMax (a : PolyRaw f) (b : PolyRaw g) : PolyRaw fun x => max (f x) (g x) :=
  ((testLe a b).cond b a).congr fun _ => (max_def _ _).symm

private theorem rawFilter {l : X → List Y} {R : X → Y → Prop} [∀ x, DecidablePred (R x)]
    (hl : PolyRaw l) (hr : Tests fun p : X × Y => R p.1 p.2) :
    PolyRaw fun x => (l x).filter fun y => decide (R x y) := by
  have h := PolyRaw.listFlatMap (f := fun x y => if R x y then [y] else []) hl
    (hr.cond (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  refine h.congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons y ys ih => by_cases hy : R x y <;> simp [hy, ih]

private theorem testSome {l : X → List Y} {R : X → Y → Prop} (hl : PolyRaw l)
    (hr : Tests fun p : X × Y => R p.1 p.2) : Tests fun x => ∃ y ∈ l x, R x y := by
  classical
  have hf := rawFilter (R := R) hl hr
  obtain ⟨t, ht, he⟩ := testLt (PolyRaw.const 0) (hf.comp PolyRaw.length)
  refine ⟨_, ht, fun x => (he x).trans ?_⟩
  simp [List.length_pos_iff, List.filter_eq_nil_iff]

private theorem testAll {l : X → List Y} {R : X → Y → Prop} (hl : PolyRaw l)
    (hr : Tests fun p : X × Y => R p.1 p.2) : Tests fun x => ∀ y ∈ l x, R x y := by
  simpa using (testSome (R := fun x y => ¬R x y) hl hr.neg).neg

private theorem testMem {l : X → List ℕ} (a : PolyRaw f) (hl : PolyRaw l) :
    Tests fun x => f x ∈ l x := by
  simpa using testSome (R := fun x y => y = f x) hl (testEq PolyRaw.snd (PolyRaw.fst.comp a))

private theorem rawProduct {l : X → List Y} {r : X → List Z} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun x => l x ×ˢ r x) :=
  PolyRaw.listFlatMap (f := fun x a => (r x).map fun b => (a, b)) hl
    (PolyRaw.listMap (f := fun p b => (p.2, b)) (PolyRaw.fst.comp hr)
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem rawHead (d : Y) : PolyRaw fun l : List Y => l.headD d := by
  refine ⟨_, polyIte polyIsEmpty (polyConst (bitEncode d)) polyFirstFrame, ?_⟩
  rintro (_ | ⟨a, l⟩)
  · rfl
  · have h : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
      simp only [List.isEmpty_eq_false_iff]
      intro he
      have := congrArg List.length he
      simp at this
    rw [PolyRaw.encode_cons, h, ite_eq_right Bool.false_ne_true, firstFrame_delimit]
    rfl

private theorem rawLookup (d : Y) : PolyRaw fun p : List Y × ℕ => p.1.getD p.2 d := by
  refine (PolyRaw.dropTakeOne.comp (rawHead d)).congr fun ⟨l, j⟩ => ?_
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj, List.drop_eq_getElem_cons hj]
    rfl
  · have he : l.length ≤ j := by omega
    simp [List.drop_eq_nil_of_le he, List.getD_eq_getElem?_getD, List.getElem?_eq_none he]

/-- A range is cheap when a list of that length is cheap, not in general for an integer. -/
private def Sized (f : X → ℕ) := PolyRaw fun x => List.range (f x)

private theorem Sized.value (h : Sized f) : PolyRaw f :=
  (PolyRaw.comp h PolyRaw.length).congr fun _ => List.length_range

private theorem Sized.plus (h : Sized f) (k : Sized g) : Sized fun x => f x + g x :=
  ((PolyRaw.append h k).comp PolyRaw.rangeLength).congr fun _ => by simp

private theorem Sized.times (h : Sized f) (k : Sized g) : Sized fun x => f x * g x :=
  ((rawProduct h k).comp PolyRaw.rangeLength).congr fun _ => by
    rw [List.length_product, List.length_range, List.length_range]

private theorem Sized.lift (h : Sized f) {u : Y → X} (hu : PolyRaw u) :
    Sized fun x => f (u x) := hu.comp h

private theorem sizedConst (t : ℕ) : Sized fun _ : X => t := PolyRaw.const _

private theorem sizedLen {l : X → List Y} (h : PolyRaw l) : Sized fun x => (l x).length :=
  h.comp PolyRaw.rangeLength

private theorem Sized.unary (h : Sized f) : PolyRaw fun x => List.replicate (f x) true :=
  (PolyRaw.listMap (f := fun _ _ => true) h (PolyRaw.const true)).congr fun x => by
    rw [List.map_const', List.length_range]

private theorem filteredHead {R : X → ℕ → Prop}
    {l : X → List ℕ} (hl : PolyRaw l) (hr : Tests fun p : X × ℕ => R p.1 p.2)
    (hne : ∀ x, l x ≠ [] → ∃ y ∈ l x, R x y)
    (hval : ∀ x y, y ∈ l x → R x y → y = f x) (hnil : ∀ x, l x = [] → f x = 0) :
    PolyRaw f := by
  classical
  refine ((rawFilter (R := R) hl hr).comp (rawHead 0)).congr fun x => ?_
  cases he : (l x).filter (fun y => decide (R x y)) with
  | nil =>
    have hx : l x = [] := by
      by_contra h
      obtain ⟨y, hy, hv⟩ := hne x h
      have hy' : y ∈ (l x).filter (fun y => decide (R x y)) :=
        List.mem_filter.mpr ⟨hy, decide_eq_true hv⟩
      rw [he] at hy'
      exact List.not_mem_nil hy'
    exact (hnil x hx).symm
  | cons y ys =>
    have hy : y ∈ (l x).filter (fun y => decide (R x y)) := he.symm ▸ List.mem_cons_self
    exact hval _ _ (List.mem_filter.mp hy).1 (of_decide_eq_true (List.mem_filter.mp hy).2)

private theorem rawLo : PolyRaw lo := by
  apply filteredHead (l := Prod.snd) (R := fun C k => ∀ j ∈ C.2, k ≤ j) PolyRaw.snd
  · refine testAll (l := fun p : Clause × ℕ => p.1.2) (R := fun p j => p.2 ≤ j)
      (PolyRaw.fst.comp PolyRaw.snd) ?_
    exact testLe (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
  · exact fun _ hn => ⟨_, List.min_mem hn, fun _ h => List.min_le_of_mem h⟩
  · intro C k hk h
    rw [lo, List.min?_eq_some_iff.mpr ⟨hk, h⟩]; rfl
  · intro C h
    change C.2 = [] at h
    rw [lo, h]; rfl

private theorem rawHi : PolyRaw hi := by
  apply filteredHead (l := Prod.snd) (R := fun C k => ∀ j ∈ C.2, j ≤ k) PolyRaw.snd
  · refine testAll (l := fun p : Clause × ℕ => p.1.2) (R := fun p j => j ≤ p.2)
      (PolyRaw.fst.comp PolyRaw.snd) ?_
    exact testLe PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)
  · exact fun _ hn => ⟨_, List.max_mem hn, fun _ h => List.le_max_of_mem h⟩
  · intro C k hk h
    rw [hi, List.max?_eq_some_iff.mpr ⟨hk, h⟩]; rfl
  · intro C h
    change C.2 = [] at h
    rw [hi, h]; rfl

private theorem rawLevel : PolyRaw level :=
  (PolyRaw.const 12).natAdd ((PolyRaw.const 2).natMul (rawHi.natSub rawLo))

private theorem rawLeg : PolyRaw legX :=
  ((PolyRaw.const 2).natMul PolyRaw.id |>.natAdd (PolyRaw.const 4)).natAdd
    ((PolyRaw.const 2).natMul (PolyRaw.id.natDiv (PolyRaw.const 4)))

private theorem rawTrunk : PolyRaw trunkX :=
  ((PolyRaw.const 10).natMul PolyRaw.id).natAdd (PolyRaw.const 2)

private theorem rawBend : PolyRaw bendY :=
  (PolyRaw.const 6).natSub ((PolyRaw.const 2).natMul (rawMod PolyRaw.id (PolyRaw.const 4)))

private theorem rawSpine : PolyRaw spine :=
  (PolyRaw.const 16).natAdd ((PolyRaw.const 8).natMul PolyRaw.id)

private theorem rawPage {s : X → Bool} (a : PolyRaw f) (hs : PolyRaw s) (b : PolyRaw g) :
    PolyRaw fun x => pageY (f x) (s x) (g x) :=
  hs.ite ((a.comp rawSpine).natAdd b) ((a.comp rawSpine).natSub b)

private theorem rawBar {c : X → Clause} (a : PolyRaw f) (h : PolyRaw c) :
    PolyRaw fun x => bar (f x) (c x) := by
  have y := rawPage a (h.comp PolyRaw.fst) (h.comp rawLevel)
  exact (((h.comp rawLo).comp rawLeg).pair y).pair (((h.comp rawHi).comp rawLeg).pair y)

private theorem rawArm {c : X → Clause} (a : PolyRaw f) (h : PolyRaw c) (b : PolyRaw g) :
    PolyRaw fun x => arm (f x) (c x) (g x) := by
  have y := rawPage a (h.comp PolyRaw.fst) (b.comp rawBend)
  exact (((b.natDiv (PolyRaw.const 4)).comp rawTrunk).pair y).pair ((b.comp rawLeg).pair y)

private theorem rawStem {c : X → Clause} (a : PolyRaw f) (h : PolyRaw c) (b : PolyRaw g) :
    PolyRaw fun x => leg (f x) (c x) (g x) := by
  have y := rawPage a (h.comp PolyRaw.fst) (b.comp rawBend)
  have z := rawPage a (h.comp PolyRaw.fst) (h.comp rawLevel)
  exact ((b.comp rawLeg).pair (rawMin z y)).pair ((b.comp rawLeg).pair (rawMax z y))

private theorem rawPole (a : PolyRaw f) (b : PolyRaw g) :
    PolyRaw fun x => pole (f x) (g x) := by
  have y := a.comp rawSpine
  have x := b.comp rawTrunk
  exact (x.pair (y.natSub (PolyRaw.const 7))).pair (x.pair (y.natAdd (PolyRaw.const 7)))

private theorem testLine {l : X → Box} {p : X → Point} (hl : PolyRaw l) (hp : PolyRaw p) :
    Tests fun x => onLine (l x) (p x) := by
  have a := hl.comp PolyRaw.fst
  have b := hl.comp PolyRaw.snd
  have x := hp.comp PolyRaw.fst
  have y := hp.comp PolyRaw.snd
  have t : PolyRaw fun _ : X => 16 := PolyRaw.const 16
  exact (testLe (t.natMul (a.comp PolyRaw.fst)) x).both
    ((testLe x (t.natMul (b.comp PolyRaw.fst))).both
      ((testLe (t.natMul (a.comp PolyRaw.snd)) y).both (testLe y (t.natMul (b.comp PolyRaw.snd)))))

variable {csOf : X → List Clause} {pt : X → Point}

private theorem testRail (hn : Sized f) (hc : PolyRaw csOf) (hp : PolyRaw pt) :
    Tests fun x => rail (f x) (csOf x) (pt x) := by
  have a := testSome (R := fun x j => onLine (pole (f x) j) (pt x)) hn
    (testLine (rawPole (PolyRaw.fst.comp hn.value) PolyRaw.snd) (PolyRaw.fst.comp hp))
  have b : Tests fun x => ∃ C ∈ csOf x, onLine (bar (f x) C) (pt x) ∨
      ∃ k ∈ C.2, onLine (leg (f x) C k) (pt x) ∨ onLine (arm (f x) C k) (pt x) := by
    refine testSome (R := fun x C => onLine (bar (f x) C) (pt x) ∨
      ∃ k ∈ C.2, onLine (leg (f x) C k) (pt x) ∨ onLine (arm (f x) C k) (pt x)) hc ?_
    have hbar := rawBar (PolyRaw.fst.comp hn.value) (PolyRaw.snd (β := Clause))
    refine (testLine hbar (PolyRaw.fst.comp hp)).either ?_
    refine testSome (l := fun p : X × Clause => p.2.2) (R := fun p k =>
      onLine (leg (f p.1) p.2 k) (pt p.1) ∨ onLine (arm (f p.1) p.2 k) (pt p.1))
      (PolyRaw.snd.comp PolyRaw.snd) ?_
    have n := (PolyRaw.fst (α := X × Clause) (β := ℕ)).comp (PolyRaw.fst.comp hn.value)
    have c := (PolyRaw.fst (α := X × Clause) (β := ℕ)).comp PolyRaw.snd
    have q := (PolyRaw.fst (α := X × Clause) (β := ℕ)).comp (PolyRaw.fst.comp hp)
    exact (testLine (rawStem n c PolyRaw.snd) q).either (testLine (rawArm n c PolyRaw.snd) q)
  obtain ⟨_, ht, he⟩ := a.either b
  refine ⟨_, ht, fun x => (he x).trans ?_⟩
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨C, hC, h | ⟨k, hk, h | h⟩⟩)
    · exact ⟨_, Or.inl ⟨j, List.mem_range.mp hj, rfl⟩, h⟩
    · exact ⟨_, Or.inr ⟨C, hC, Or.inl rfl⟩, h⟩
    · exact ⟨_, Or.inr ⟨C, hC, Or.inr ⟨k, hk, Or.inl rfl⟩⟩, h⟩
    exact ⟨_, Or.inr ⟨C, hC, Or.inr ⟨k, hk, Or.inr rfl⟩⟩, h⟩
  rintro ⟨L, ⟨j, hj, rfl⟩ | ⟨C, hC, rfl | ⟨k, hk, rfl | rfl⟩⟩, h⟩
  · exact Or.inl ⟨_, List.mem_range.mpr hj, h⟩
  · exact Or.inr ⟨_, hC, Or.inl h⟩
  · exact Or.inr ⟨_, hC, Or.inr ⟨_, hk, Or.inl h⟩⟩
  exact Or.inr ⟨_, hC, Or.inr ⟨_, hk, Or.inr h⟩⟩

private theorem rawWidth : PolyRaw width :=
  ((PolyRaw.const 10).natMul PolyRaw.id).natAdd (PolyRaw.const 1)

private theorem rawHeight : PolyRaw height := (PolyRaw.const 2).natMul rawSpine

private theorem rawGate {c : X → Clause} (a : PolyRaw f) (h : PolyRaw c) :
    PolyRaw fun x => gateY (f x) (c x) := by
  have y := rawPage a (h.comp PolyRaw.fst) (h.comp rawLevel)
  exact (h.comp PolyRaw.fst).ite (y.natSub (PolyRaw.const 2)) (y.natAdd (PolyRaw.const 1))

private theorem testDoorX {i j : X → ℕ} (hn : Sized f) (hc : PolyRaw csOf)
    (a : PolyRaw i) (b : PolyRaw j) : Tests fun x => doorX (f x) (csOf x) (i x) (j x) := by
  have x := (PolyRaw.const 16).natMul a
  have y := ((PolyRaw.const 16).natMul b).natAdd (PolyRaw.const 8)
  refine (testLt (PolyRaw.const 0) a).both ((testLt a (hn.value.comp rawWidth)).both
    ((testLt b (hn.value.comp rawHeight)).both ((testRail hn hc (x.pair y)).neg.either ?_)))
  refine testSome (R := fun x C => ∃ k ∈ C.2, legX k = i x ∧ gateY (f x) C = j x) hc ?_
  refine testSome (l := fun p : X × Clause => p.2.2)
    (R := fun p k => legX k = i p.1 ∧ gateY (f p.1) p.2 = j p.1) (PolyRaw.snd.comp PolyRaw.snd) ?_
  have h := (PolyRaw.fst (α := X × Clause) (β := ℕ)).comp PolyRaw.fst
  exact (testEq (PolyRaw.snd.comp rawLeg) (h.comp a)).both
    (testEq (rawGate (h.comp hn.value) (PolyRaw.fst.comp PolyRaw.snd)) (h.comp b))

private theorem testDoorY {i j : X → ℕ} (hn : Sized f) (hc : PolyRaw csOf)
    (a : PolyRaw i) (b : PolyRaw j) : Tests fun x => doorY (f x) (csOf x) (i x) (j x) := by
  have x := ((PolyRaw.const 16).natMul a).natAdd (PolyRaw.const 8)
  have y := (PolyRaw.const 16).natMul b
  exact (testLt a (hn.value.comp rawWidth)).both ((testLt (PolyRaw.const 0) b).both
    ((testLt b (hn.value.comp rawHeight)).both (testRail hn hc (x.pair y)).neg))

private theorem testAcross (hp : PolyRaw pt) : Tests fun x => acrossX (pt x) := by
  have u := rawMod (hp.comp PolyRaw.fst) (PolyRaw.const 16)
  have v := rawMod (hp.comp PolyRaw.snd) (PolyRaw.const 16)
  exact ((testEq v (PolyRaw.const 6)).either (testEq v (PolyRaw.const 10))).both
    ((testLe u (PolyRaw.const 3)).either (testLe (PolyRaw.const 13) u))

private theorem testDark (hn : Sized f) (hc : PolyRaw csOf) (hp : PolyRaw pt) :
    Tests fun x => dark (f x) (csOf x) (pt x) := by
  have x := hp.comp PolyRaw.fst
  have y := hp.comp PolyRaw.snd
  have t : PolyRaw fun _ : X => 16 := PolyRaw.const 16
  refine (testRail hn hc hp).either (((testAcross hp).both
    (testDoorX hn hc ((x.natAdd (PolyRaw.const 3)).natDiv t) (y.natDiv t))).either ?_)
  exact (testAcross (y.pair x)).both
    (testDoorY hn hc (x.natDiv t) ((y.natAdd (PolyRaw.const 3)).natDiv t))

private theorem testRing (a : PolyRaw f) (b : PolyRaw g) : Tests fun x => ring (f x) (g x) := by
  have t : PolyRaw fun _ : X => 4 := PolyRaw.const 4
  have u : PolyRaw fun _ : X => 12 := PolyRaw.const 12
  exact (testLe t a).both ((testLe a u).both ((testLe t b).both ((testLe b u).both
    ((testEq a t).either ((testEq a u).either ((testEq b t).either (testEq b u)))))))

private theorem rawClock (a : PolyRaw f) (b : PolyRaw g) :
    PolyRaw fun x => clockwise (f x) (g x) := by
  have t : PolyRaw fun _ : X => 4 := PolyRaw.const 4
  have u : PolyRaw fun _ : X => 12 := PolyRaw.const 12
  exact ((testEq b u).both (testLt a u)).cond (PolyRaw.const 0)
    (((testEq a u).both (testLt t b)).cond (PolyRaw.const 3)
      (((testEq b t).both (testLt t a)).cond (PolyRaw.const 2) (PolyRaw.const 1)))

private theorem rawFiller (a : PolyRaw f) (hp : PolyRaw pt) :
    PolyRaw fun x => filler (f x) (pt x) := by
  have t : PolyRaw fun _ : X => 16 := PolyRaw.const 16
  have x := hp.comp PolyRaw.fst
  have y := hp.comp PolyRaw.snd
  have v := rawMod y t
  exact (testEq y (t.natMul (a.comp rawHeight))).cond (PolyRaw.const 3)
    ((testLt v (PolyRaw.const 4)).cond (PolyRaw.const 1)
      ((testLt (PolyRaw.const 12) v).cond (PolyRaw.const 3)
        ((testEq x (t.natMul (a.comp rawWidth))).cond (PolyRaw.const 2)
          ((testLt (rawMod x t) (PolyRaw.const 4)).cond (PolyRaw.const 0) (PolyRaw.const 2)))))

open Classical in
private theorem rawArrow (hn : Sized f) (hc : PolyRaw csOf) (hp : PolyRaw pt) :
    PolyRaw fun x => arrow (f x) (csOf x) (pt x) := by
  have t : PolyRaw fun _ : X => 16 := PolyRaw.const 16
  have x := hp.comp PolyRaw.fst
  have y := hp.comp PolyRaw.snd
  have u := rawMod x t
  have v := rawMod y t
  have a := x.natDiv t
  have b := y.natDiv t
  have up := (testEq u (PolyRaw.const 6)).both ((testEq v (PolyRaw.const 12)).both
    (testDoorY hn hc a (b.natAdd (PolyRaw.const 1))))
  have right := (testEq u (PolyRaw.const 12)).both ((testEq v (PolyRaw.const 10)).both
    (testDoorX hn hc (a.natAdd (PolyRaw.const 1)) b))
  have down := (testEq u (PolyRaw.const 10)).both ((testEq v (PolyRaw.const 4)).both
    (testDoorY hn hc a b))
  have left := (testEq u (PolyRaw.const 4)).both ((testEq v (PolyRaw.const 6)).both
    (testDoorX hn hc a b))
  exact (testRing u v).cond (up.cond (PolyRaw.const 1) (right.cond (PolyRaw.const 0)
    (down.cond (PolyRaw.const 3) (left.cond (PolyRaw.const 2) (rawClock u v)))))
      (rawFiller hn.value hp)

private theorem testSource (a : PolyRaw f) (b : PolyRaw g) (hp : PolyRaw pt) (t : ℕ) :
    Tests fun x => (source (f x) (g x) t).1 = pt x := by
  have u := ((PolyRaw.const 16).natMul a).natSub (PolyRaw.const 1)
  have v := (PolyRaw.const 16).natMul b
  simpa only [source, Prod.ext_iff] using
    (testEq u (hp.comp PolyRaw.fst)).both (testEq v (hp.comp PolyRaw.snd))

open Classical in
private theorem rawFire (hn : Sized f) (hc : PolyRaw csOf) (hp : PolyRaw pt) :
    PolyRaw fun x => fire (f x) (csOf x) (pt x) := by
  have a : Tests fun x => isBulb (f x) (pt x) := by
    refine testSome (R := fun x j => (bulb (f x) j).1 = pt x) hn ?_
    exact testSource (PolyRaw.snd.comp rawTrunk) (PolyRaw.fst.comp (hn.value.comp rawSpine))
      (PolyRaw.fst.comp hp) 1
  have b : Tests fun x => isLamp (f x) (csOf x) (pt x) := by
    refine testSome (R := fun x C => (lamp (f x) C).1 = pt x) hc ?_
    exact testSource (PolyRaw.snd.comp (rawLo.comp rawLeg))
      (rawPage (PolyRaw.fst.comp hn.value) (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.snd.comp rawLevel)) (PolyRaw.fst.comp hp) 4
  exact hp.pair (a.cond (PolyRaw.const (0, true, 1)) (b.cond (PolyRaw.const (0, true, 4))
    ((rawArrow hn hc hp).pair (PolyRaw.const (false, 0)))))

open Classical in
private theorem rawBoard (hn : Sized f) (hc : PolyRaw csOf) :
    PolyRaw fun x => board (f x) (csOf x) := by
  have w : Sized fun x => width (f x) := ((sizedConst 10).times hn).plus (sizedConst 1)
  have h : Sized fun x => height (f x) :=
    (sizedConst 2).times ((sizedConst 16).plus ((sizedConst 8).times hn))
  have u := ((sizedConst 16).times w).plus (sizedConst 1)
  have v := ((sizedConst 16).times h).plus (sizedConst 1)
  have proj := PolyRaw.fst (α := X) (β := Point)
  have hp := PolyRaw.snd (α := X) (β := Point)
  have hh := hn.lift proj
  have hc' := proj.comp hc
  have occupied := rawFilter (R := fun x p => ¬dark (f x) (csOf x) p) (rawProduct u v)
    (testDark hh hc' hp).neg
  exact u.unary.pair (v.unary.pair (PolyRaw.listMap (f := fun x p => fire (f x) (csOf x) p)
    occupied (rawFire hh hc' hp)))

private theorem rawFlip : PolyRaw flipRow :=
  (testEq (rawMod PolyRaw.id (PolyRaw.const 2)) (PolyRaw.const 1)).dec

private theorem rawSlot {i j : X → ℕ} (a : PolyRaw f) (b : PolyRaw i) (c : PolyRaw j)
    (t : PolyRaw g) : PolyRaw fun x => slot (f x) (i x) (j x) (g x) := by
  have hf := b.comp rawFlip
  have loc := hf.ite ((a.natSub (PolyRaw.const 1)).natSub c) c
  exact ((PolyRaw.const 576).natMul ((a.natMul b).natAdd loc)).natAdd
    (hf.ite ((PolyRaw.const 575).natSub t) t)

private theorem rawRealize {i j : X → ℕ} {c : X → Clause}
    (a : PolyRaw f) (b : PolyRaw i) (h : PolyRaw j) (g : PolyRaw c) :
    PolyRaw fun x => realize (f x) (i x) (j x) (c x) := by
  have proj := PolyRaw.fst (α := X) (β := ℕ)
  exact (PolyRaw.boolOp xor (g.comp PolyRaw.fst) (b.comp rawFlip)).pair
    (PolyRaw.listMap (f := fun x k => slot (f x) (i x) (j x) k) (g.comp PolyRaw.snd)
      (rawSlot (proj.comp a) (proj.comp b) (proj.comp h) PolyRaw.snd))

private theorem rawPairClause {s : X → Bool} (hs : PolyRaw s) (a : PolyRaw f) (b : PolyRaw g) :
    PolyRaw fun x => (s x, [f x, g x]) := hs.pair (a.cons b.singleton)

private theorem rawCell {i j : X → ℕ} {hit : X → Bool} (m : PolyRaw f) (n : PolyRaw g)
    (a : PolyRaw i) (b : PolyRaw j) (ht : PolyRaw hit) :
    PolyRaw fun x => emitCell (f x) (g x) (i x) (j x) (hit x) := by
  have proj := PolyRaw.fst (α := X) (β := Clause)
  have table : PolyRaw fun x => contacts (hit x) :=
    (ht.ite (PolyRaw.const (contacts true)) (PolyRaw.const (contacts false))).congr
      fun x => by cases hit x <;> rfl
  have localCs := PolyRaw.listMap (f := fun x => realize (g x) (i x) (j x)) table
    (rawRealize (proj.comp n) (proj.comp a) (proj.comp b) PolyRaw.snd)
  have i' := a.natAdd (PolyRaw.const 1)
  have j' := b.natAdd (PolyRaw.const 1)
  have pg := a.comp rawFlip
  have here (k : ℕ) := rawSlot n a b (PolyRaw.const k)
  have east (k : ℕ) := rawSlot n a j' (PolyRaw.const k)
  have south (k : ℕ) := rawSlot n i' b (PolyRaw.const k)
  have across : PolyRaw fun x => joint (g x) (i x) (j x) :=
    (rawPairClause pg (here 572) (east 3)).cons (rawPairClause pg (here 575) (east 0)).singleton
  have below : PolyRaw fun x => bridge (g x) (i x) (j x) :=
    (rawPairClause pg (here 416) (south 64)).cons (rawPairClause pg (here 419) (south 67)).singleton
  have pin (k : ℕ) := (rawRealize n a b (PolyRaw.const (false, [k]))).singleton
  exact ((localCs.append ((testEq b (PolyRaw.const 0)).cond (pin 2) PolyRaw.nil)).append
    ((testLt j' n).cond across (pin 573))).append ((testLt i' m).cond below PolyRaw.nil)

private theorem rawMarked {i j : X → ℕ} {rs : X → Rows} {xs : X → List ℕ}
    (a : PolyRaw rs) (b : PolyRaw xs) (u : PolyRaw i) (v : PolyRaw j) :
    PolyRaw fun x => marked (rs x) (xs x) (i x) (j x) :=
  (testMem ((b.pair v).comp (rawLookup 0)) ((a.pair u).comp (rawLookup []))).dec

private theorem rawFormula {rs : X → Rows} {xs : X → List ℕ} (a : PolyRaw rs) (b : PolyRaw xs) :
    PolyRaw fun x => formula (rs x) (xs x) := by
  refine PolyRaw.listFlatMap (f := fun x i => (List.range (xs x).length).flatMap fun j =>
    emitCell (rs x).length (xs x).length i j (marked (rs x) (xs x) i j)) (sizedLen a) ?_
  refine PolyRaw.listFlatMap (h := fun p : X × ℕ => List.range (xs p.1).length)
    (f := fun (p : X × ℕ) (j : ℕ) => emitCell (rs p.1).length (xs p.1).length p.2 j
      (marked (rs p.1) (xs p.1) p.2 j)) ((sizedLen b).lift PolyRaw.fst) ?_
  have proj := (PolyRaw.fst (α := X × ℕ) (β := ℕ)).comp PolyRaw.fst
  have i := (PolyRaw.fst (α := X × ℕ) (β := ℕ)).comp PolyRaw.snd
  exact rawCell ((proj.comp a).comp PolyRaw.length) ((proj.comp b).comp PolyRaw.length)
    i PolyRaw.snd (rawMarked (proj.comp a) (proj.comp b) i PolyRaw.snd)

private theorem rawOccurrence : PolyRaw occurrence :=
  PolyRaw.fst.pair (PolyRaw.listMap (f := fun _ x => 4 * x + 1) PolyRaw.snd
    (((PolyRaw.const 4).natMul PolyRaw.snd).natAdd (PolyRaw.const 1)))

private theorem rawTie (hf : PolyRaw f) (c : Bool) : PolyRaw fun x => tie (f x) c :=
  rawPairClause (PolyRaw.const c) (((PolyRaw.const 4).natMul hf).natAdd (PolyRaw.const 2))
    ((PolyRaw.const 4).natMul (hf.natAdd (PolyRaw.const 1)))

private theorem rawJoins (m : Sized f) (n : Sized g) : PolyRaw fun x => joins (f x) (g x) := by
  let atPair (x : X) (i j k : ℕ) :=
    let p := min (slot (g x) i j k) (slot (g x) i j (k + 1))
    if k % 32 < 31 then [tie p false, tie p true] else []
  refine PolyRaw.listFlatMap (f := fun x i => (List.range (g x)).flatMap fun j =>
    (List.range 575).flatMap (atPair x i j)) m ?_
  refine PolyRaw.listFlatMap (h := fun p : X × ℕ => List.range (g p.1))
    (f := fun (p : X × ℕ) (j : ℕ) => (List.range 575).flatMap (atPair p.1 p.2 j))
    (n.lift PolyRaw.fst) ?_
  refine PolyRaw.listFlatMap (h := fun _ : (X × ℕ) × ℕ => List.range 575)
    (f := fun p : (X × ℕ) × ℕ => atPair p.1.1 p.1.2 p.2) (PolyRaw.const _) ?_
  have u := PolyRaw.fst (α := (X × ℕ) × ℕ) (β := ℕ)
  have v := u.comp PolyRaw.fst
  have k := PolyRaw.snd (α := (X × ℕ) × ℕ) (β := ℕ)
  have h {t : ((X × ℕ) × ℕ) × ℕ → ℕ} (ht : PolyRaw t) :=
    rawSlot (v.comp (PolyRaw.fst.comp n.value)) (v.comp PolyRaw.snd) (u.comp PolyRaw.snd) ht
  have p := rawMin (h k) (h (k.natAdd (PolyRaw.const 1)))
  exact (testLt (rawMod k (PolyRaw.const 32)) (PolyRaw.const 31)).cond
    ((rawTie p false).cons (rawTie p true).singleton) PolyRaw.nil

private theorem rawIncidence : PolyRaw fun x : Rows × List ℕ => incidenceBoard x.1 x.2 := by
  have a := PolyRaw.fst (α := Rows) (β := List ℕ)
  have b := PolyRaw.snd (α := Rows) (β := List ℕ)
  have h := PolyRaw.listMap (f := fun _ => occurrence) (rawFormula a b)
    (PolyRaw.snd.comp rawOccurrence)
  exact rawBoard ((sizedConst 576).times ((sizedLen b).times (sizedLen a)))
    (h.append (rawJoins (sizedLen a) (sizedLen b)))

end Encoding

/-! ### Validate the input and enumerate its occurring names -/

private def firstNames (l : List ℕ) :=
  (l.zipIdx.filter fun p => decide (∀ q ∈ l.zipIdx, q.1 = p.1 → p.2 ≤ q.2)).map Prod.fst

private theorem firstNames_nodup (l : List ℕ) : (firstNames l).Nodup := by
  have hn := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd l)
  apply List.Nodup.map_on _ (hn.filter _)
  intro a ha b hb he
  obtain ⟨ha, h₁⟩ := List.mem_filter.mp ha
  obtain ⟨hb, h₂⟩ := List.mem_filter.mp hb
  exact Prod.ext he (le_antisymm (of_decide_eq_true h₁ b hb he.symm)
    (of_decide_eq_true h₂ a ha he))

private theorem firstNames_mem (l : List ℕ) (x : ℕ) : x ∈ firstNames l ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact List.mem_iff_getElem?.mpr ⟨_, List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp ha).1⟩
  · intro h
    have hn := List.mem_iff_getElem?.mp h
    refine List.mem_map.mpr ⟨(x, Nat.find hn), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr (Nat.find_spec hn), decide_eq_true ?_⟩, rfl⟩
    intro q hq he
    exact Nat.find_min' hn ((List.mem_zipIdx_iff_getElem?.mp hq).trans (congrArg some he))

private theorem rawNames : PolyRaw firstNames := by
  have hz := PolyRaw.zipIdx (δ := ℕ)
  refine PolyRaw.listMap (f := fun _ => Prod.fst) (rawFilter (R := fun l p =>
    ∀ q ∈ l.zipIdx, q.1 = p.1 → p.2 ≤ q.2) hz ?_) (PolyRaw.snd.comp PolyRaw.fst)
  refine testAll (l := fun p : List ℕ × Point => p.1.zipIdx)
    (R := fun p q => q.1 = p.2.1 → p.2.2 ≤ q.2) (PolyRaw.fst.comp hz) ?_
  have a := (PolyRaw.fst (α := List ℕ × Point) (β := Point)).comp PolyRaw.snd
  have b := PolyRaw.snd (α := List ℕ × Point) (β := Point)
  simpa only [imp_iff_not_or] using
    (testEq (b.comp PolyRaw.fst) (a.comp PolyRaw.fst)).neg.either
      (testLe (a.comp PolyRaw.snd) (b.comp PolyRaw.snd))

private theorem testNodup : Tests fun l : List ℕ => l.Nodup := by
  obtain ⟨t, ht, he⟩ := testEq (rawNames.comp PolyRaw.length) PolyRaw.length
  refine ⟨t, ht, fun l => (he l).trans ?_⟩
  have hp := (List.perm_ext_iff_of_nodup (firstNames_nodup l) (List.nodup_dedup l)).mpr
    (fun x => (firstNames_mem l x).trans List.mem_dedup.symm)
  change (firstNames l).length = l.length ↔ l.Nodup
  rw [List.nodup_iff_length_dedup_eq, hp.length_eq]

private abbrev Input := ExactHittingSet.ExactHittingSetInstance

private def valid (i : Input) :=
  ExactHittingSet.WellFormed i ∧ ∀ row ∈ i.2, 0 < row.length

private theorem testValid : Tests valid := by
  have a := PolyRaw.snd (α := ℕ) (β := Rows)
  have row := PolyRaw.snd (α := Input) (β := List ℕ)
  refine Tests.both (testAll (R := fun (i : Input) (s : List ℕ) =>
      s.Nodup ∧ ∀ x ∈ s, x < i.1) a ?_)
    (testAll (R := fun _ (s : List ℕ) => 0 < s.length) a
      (testLt (PolyRaw.const 0) (row.comp PolyRaw.length)))
  refine (testNodup.lift row).both (testAll (R := fun (p : Input × List ℕ) x => x < p.1.1) row ?_)
  exact testLt PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))

private def reject : HotaruBeamInstance := ([false], [], [])

open Classical in
private noncomputable def translate (i : Input) : HotaruBeamInstance :=
  if valid i then
    if i.2.length = 0 then board 0 [] else incidenceBoard i.2 (firstNames i.2.flatten)
  else reject

open Classical in
private theorem rawTranslate : PolyRaw translate := by
  have a := PolyRaw.snd (α := ℕ) (β := Rows)
  have cols := (a.comp PolyRaw.flatten).comp rawNames
  exact testValid.cond ((testEq (a.comp PolyRaw.length) (PolyRaw.const 0)).cond
    (PolyRaw.const (board 0 [])) ((a.pair cols).comp rawIncidence)) (PolyRaw.const reject)

private noncomputable def reduce (bits : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Input) bits).elim reject translate)

private theorem reduce_poly : IsPolyTime reduce := by
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
    polyDecodable_nat))
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
    polyCanonical_nat))
  exact (PolyRaw.decodeElim hc hd rawTranslate reject).comp polyEncode

private theorem reject_bad : ¬WellFormed reject := by simp [WellFormed, reject]

private theorem vacuous_board : HotaruBeamFeasible (board 0 []) :=
  (show Ordered 0 [] by simp [Ordered]).complete
    ⟨fun _ => false, fun _ => 0, by simp, by simp⟩

private theorem translate_correct (i : Input) :
    WellFormed (translate i) ∧ HotaruBeamFeasible (translate i) ↔
      ExactHittingSet.WellFormed i ∧ ExactHittingSet.ExactHittingSetFeasible i := by
  classical
  unfold translate
  split
  · rename_i h
    rw [and_iff_right h.1]
    split
    · rename_i he
      rw [and_iff_right board_wellFormed, iff_true_intro vacuous_board, true_iff]
      exact ⟨∅, by simp, by rw [List.length_eq_zero_iff.mp he]; simp⟩
    · rename_i he
      let xs := firstNames i.2.flatten
      have mem := firstNames_mem i.2.flatten
      have pos : 0 < xs.length := by
        have hz : 0 < i.2.length := by omega
        have hs := h.2 _ (List.getElem_mem (l := i.2) hz)
        have hu := List.getElem_mem (l := i.2[0]) hs
        have hx : i.2[0][0] ∈ xs := (mem _).mpr (List.mem_flatten.mpr
          ⟨i.2[0], List.getElem_mem hz, hu⟩)
        exact List.length_pos_iff.mpr (List.ne_nil_of_mem hx)
      have hw : ExactHittingSet.WellFormed (i.1, i.2) := h.1
      exact ⟨fun h => incidence_sound hw (firstNames_nodup _) mem pos h.2,
        fun e => ⟨board_wellFormed, incidence_complete hw (firstNames_nodup _) mem pos e⟩⟩
  · rename_i h
    refine ⟨fun e => (reject_bad e.1).elim, ?_⟩
    rintro ⟨hw, W, _, hW⟩
    refine False.elim (h ⟨hw, ?_⟩)
    intro row hr
    have := hW _ hr
    have := List.length_filter_le (fun x => decide (x ∈ W)) row
    omega

private theorem reduce_correct (bits : List Bool) :
    ExactHittingSet.exactHittingSetDec bits = hotaruBeamDec (reduce bits) := by
  classical
  rw [Bool.eq_iff_iff]
  simp only [reduce, hotaruBeamDec, ExactHittingSet.exactHittingSetDec, bitDecode_bitEncode]
  cases bitDecode (α := Input) bits with
  | none => simp [reject_bad]
  | some i =>
    change decide (ExactHittingSet.WellFormed i ∧
      ExactHittingSet.ExactHittingSetFeasible i) = true ↔
      decide (WellFormed (translate i) ∧ HotaruBeamFeasible (translate i)) = true
    rw [decide_eq_true_eq, decide_eq_true_eq, translate_correct]

/-- **SAT reduces to HOTARU BEAM.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Otsuji, Fulla and Fukunaga, COCOON 2024 (LNCS, 2025), pp.
239-251, Theorem 1. -/
public theorem satDec_polyManyOneRed_hotaruBeam :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hotaruBeamDec :=
  ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.HotaruBeam
