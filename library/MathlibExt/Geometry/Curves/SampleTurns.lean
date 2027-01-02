/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.Rotate
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Measuring bend by sampling a traversal

Sample the traversal, not just its image. Only displacements of length zero are
removed. The cyclic convention closes the polygon before removing those displacements
and counts the turn from the last surviving direction to the first.
-/

noncomputable section

open Set InnerProductGeometry
open scoped ENNReal

namespace MathlibExt

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

open Classical in
/-- Unsigned turn of an ordered list of positions in Euclidean space. Sum angles
between successive nonzero forward chords. If `cyclic` is true, include the closing
chord and the last-to-first turn. A list with no nonzero chord contributes zero. -/
@[expose] public def sampledTurn (cyclic : Bool) (p : List V) : ℝ :=
  let q := if cyclic then p ++ p.take 1 else p
  let e := (q.zipWith (fun a b ↦ b - a) q.tail).filter fun v ↦ decide (v ≠ 0)
  let w := if cyclic then e ++ e.take 1 else e
  (w.zipWith (fun a b ↦ angle a b) w.tail).sum

private theorem wrap_zip {α β : Type*} (f : α → α → β) (p : List α) :
    (p ++ p.take 1).zipWith f (p ++ p.take 1).tail = p.zipWith f (p.rotate 1) := by
  cases p with
  | nil => rfl
  | cons x xs =>
    have h : (x :: xs).length = (xs ++ [x]).length := by simp
    simpa using List.zipWith_append (f := f) (l₁' := [x]) (l₂' := []) h

private theorem wrap_rotated {α β : Type*} (f : α → α → β) {p q : List α}
    (h : List.IsRotated p q) :
    List.IsRotated ((p ++ p.take 1).zipWith f (p ++ p.take 1).tail)
      ((q ++ q.take 1).zipWith f (q ++ q.take 1).tail) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k, ?_⟩
  rw [wrap_zip, wrap_zip, List.zipWith_rotate_distrib f _ _ k (by simp),
    List.rotate_rotate, List.rotate_rotate, Nat.add_comm 1 k]

-- Filtering before rotating need not preserve the number of places rotated.
private theorem filter_rotated {α : Type*} (f : α → Bool) {p q : List α}
    (h : List.IsRotated p q) : List.IsRotated (p.filter f) (q.filter f) := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hk, List.filter_append]
  conv => lhs; rw [← List.take_append_drop k p, List.filter_append]
  exact List.isRotated_append

/-- Moving the starting point of a cyclic sample preserves its turn, including when
some successive positions coincide. -/
public theorem sampledTurn_cyclic_eq {p q : List V} (h : List.IsRotated p q) :
    sampledTurn true p = sampledTurn true q := by
  classical
  have hedges := filter_rotated (fun v : V ↦ decide (v ≠ 0))
    (wrap_rotated (fun a b ↦ b - a) h)
  exact (wrap_rotated (fun a b ↦ angle a b) hedges).perm.sum_eq

/-- An out-and-back cycle on two distinct positions makes two turns of `π`. -/
public theorem sampledTurn_pair {x y : V} (h : x ≠ y) : sampledTurn true [x, y] = 2 * Real.pi := by
  have hn := sub_ne_zero.mpr h
  have hm := sub_ne_zero.mpr h.symm
  have hπ : angle (x - y) (y - x) = Real.pi := by
    rw [← neg_sub x y]
    exact angle_self_neg_of_ne_zero hn
  have hπ' := (angle_comm (y - x) (x - y)).trans hπ
  simp [sampledTurn, hn, hm, hπ, hπ', two_mul]

private theorem turn_constant (cyclic : Bool) (v : V) (m : ℕ) :
    sampledTurn cyclic (List.replicate m v) = 0 := by
  cases cyclic <;> simp [sampledTurn, List.take_replicate, List.tail_replicate,
    List.zipWith_replicate]

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Supremum of the unsigned turns of finite samples of `f` in parameter order.
For an arc, add both endpoints to a strictly increasing interior list. For a loop,
sample the half-open interval `[a,b)` and close each polygon cyclically. The supremum
can be infinite. This sampling formula does not itself need continuity. -/
@[expose] public def sampledBending (cyclic : Bool) (a b : α) (f : α → V) : ℝ≥0∞ :=
  ⨆ t : List α, ⨆ (_ : t.Pairwise (· < ·)),
    ⨆ (_ : ∀ x ∈ t, x ∈ if cyclic then Ico a b else Ioo a b),
      ENNReal.ofReal (sampledTurn cyclic ((if cyclic then t else a :: (t ++ [b])).map f))

/-- Both sampling conventions give zero bending to any constant traversal. -/
public theorem sampledBending_const (cyclic : Bool) (a b : α) (v : V) :
    sampledBending cyclic a b (fun _ ↦ v) = 0 := by
  apply le_antisymm _ bot_le
  refine iSup_le fun t ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ ?_
  rw [List.map_const', turn_constant, ENNReal.ofReal_zero, ENNReal.bot_eq_zero]

private theorem transport_le (cyclic : Bool) (a b : α) (f : β → V) (e : α ≃o β) :
    sampledBending cyclic a b (f ∘ e) ≤ sampledBending cyclic (e a) (e b) f := by
  refine iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun h ↦ ?_
  have hpair : (t.map e).Pairwise (· < ·) := by
    simpa only [List.pairwise_map, e.lt_iff_lt] using ht
  refine le_iSup₂_of_le (t.map e) hpair (le_iSup_of_le ?_ ?_)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' := h x hx
    cases cyclic <;> simpa [mem_Ioo, mem_Ico] using hx'
  · cases cyclic <;> simp

/-- Transporting a traversal by an order isomorphism preserves both sampled suprema
when the endpoints are transported along with it. -/
public theorem sampledBending_comp (cyclic : Bool) (a b : α) (f : β → V) (e : α ≃o β) :
    sampledBending cyclic a b (f ∘ e) = sampledBending cyclic (e a) (e b) f := by
  refine le_antisymm (transport_le cyclic a b f e) ?_
  have h := transport_le cyclic (e a) (e b) (f ∘ e) e.symm
  have eq : (f ∘ e) ∘ e.symm = f := funext fun x ↦ congrArg f (e.apply_symm_apply x)
  rwa [eq, e.symm_apply_apply, e.symm_apply_apply] at h

/-- Total bending of a continuous traversal of a compact real interval `a ≤ b`,
including both endpoints in each polygonal sample and no turn across the ends. -/
@[expose] public def intervalBending {a b : ℝ} (hab : a ≤ b) (f : C(Icc a b, V)) : ℝ≥0∞ :=
  sampledBending false (⟨a, le_rfl, hab⟩ : Icc a b) ⟨b, hab, le_rfl⟩ f

/-- A continuous traversal of a compact interval has the same total bending after
any increasing bijection from another compact interval, including singleton intervals. -/
public theorem intervalBending_comp {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f : C(Icc c d, V)) (e : Icc a b ≃o Icc c d) :
    intervalBending hab (f.comp ⟨e, e.continuous⟩) = intervalBending hcd f := by
  have : Fact (a ≤ b) := ⟨hab⟩
  have : Fact (c ≤ d) := ⟨hcd⟩
  have h := sampledBending_comp false ⊥ ⊤ f e
  rw [e.map_bot, e.map_top] at h
  exact h

/-- Restricting a continuous traversal of `[a,b]` to the interval subtype gives the
same bending as the formula using real parameters. Values outside `[a,b]` do not enter. -/
public theorem intervalBending_restrict {a b : ℝ} (hab : a ≤ b) (f : ℝ → V)
    (hf : ContinuousOn f (Icc a b)) :
    intervalBending hab ⟨_, hf.domRestrict⟩ = sampledBending false a b f := by
  let l : Icc a b := ⟨a, le_rfl, hab⟩
  let r : Icc a b := ⟨b, hab, le_rfl⟩
  have eq (t : List (Icc a b)) :
      (l :: (t ++ [r])).map (fun i ↦ f i.val) = (a :: (t.map Subtype.val ++ [b])).map f := by
    simp [l, r]
  apply le_antisymm
  · refine iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun h ↦ ?_
    have hp : (t.map Subtype.val).Pairwise (· < ·) := List.pairwise_map.mpr ht
    refine le_iSup₂_of_le (t.map Subtype.val) hp (le_iSup_of_le ?_ ?_)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h y hy
    · exact le_of_eq (congrArg (fun s ↦ ENNReal.ofReal (sampledTurn false s)) (eq t))
  · refine iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun h ↦ ?_
    change ∀ i ∈ t, i ∈ Ioo a b at h
    let u : List (Icc a b) := t.attach.map fun i : {x // x ∈ t} ↦
      ⟨i.val, Ioo_subset_Icc_self (h i.val i.property)⟩
    have hu : u.map Subtype.val = t := by
      unfold u
      rw [List.map_map]
      exact t.attach_map_subtype_val
    have hp : (u.map Subtype.val).Pairwise (· < ·) := by rwa [hu]
    rw [List.pairwise_map] at hp
    refine le_iSup₂_of_le u hp (le_iSup_of_le ?_ ?_)
    · intro i hi
      exact h i.val (hu ▸ List.mem_map_of_mem (f := Subtype.val) hi)
    · have he := eq u
      rw [hu] at he
      exact le_of_eq (congrArg (fun s ↦ ENNReal.ofReal (sampledTurn false s)) he.symm)

/-- Total bending of a continuous traversal of the circle `ℝ / ℤ`. Take all strictly
increasing finite samples of representatives in `[0,1)`, starting at any cyclic rotation.
The last-to-first chord and turn are included. Different visits to a position remain
distinct, and the supremum may be infinite. -/
@[expose] public def circleBending (f : C(AddCircle (1 : ℝ), V)) : ℝ≥0∞ :=
  ⨆ t : List ℝ, ⨆ (_ : t.Pairwise (· < ·)), ⨆ (_ : ∀ x ∈ t, x ∈ Ico (0 : ℝ) 1),
    ⨆ k : ℕ, ENNReal.ofReal (sampledTurn true ((t.rotate k).map fun x : ℝ ↦ f x))

/-- The bending of a continuous circle traversal can be computed with increasing
representatives in `[0,1)` alone, since rotating the first vertex changes no turn sum. -/
public theorem circleBending_eq (f : C(AddCircle (1 : ℝ), V)) :
    circleBending f = sampledBending true (0 : ℝ) 1 (fun x ↦ f x) := by
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rw [List.map_rotate, sampledTurn_cyclic_eq (List.IsRotated.forall _ k)]
    exact le_rfl
  · refine le_iSup_of_le 0 ?_
    rw [List.rotate_zero]
    exact le_rfl

/-- A traversal continuous on `[0,1]` with equal endpoints descends to a continuous
circle traversal whose bending is exactly the cyclic sample supremum. -/
public theorem circleBending_lift (f : ℝ → V) (hf : ContinuousOn f (Icc 0 1))
    (he : f 0 = f 1) :
    circleBending ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous he hf⟩ =
      sampledBending true (0 : ℝ) 1 f := by
  rw [circleBending_eq]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ iSup_congr fun ht ↦ ?_
  have eq : (t.map fun x : ℝ ↦ AddCircle.liftIco 1 0 f x) = t.map f :=
    List.map_congr_left fun x hx ↦ AddCircle.liftIco_zero_coe_apply (f := f) (ht x hx)
  exact congrArg (fun s ↦ ENNReal.ofReal (sampledTurn true s)) eq

/-- On the unit interval a constant traversal has zero arc and cyclic bending, and a
two-position cycle with distinct positions turns through `2π`. An increasing order
isomorphism of the real line fixing zero and one preserves the bending of continuous
traversals, including their cyclic bending when the endpoints agree. Continuity and
endpoint agreement specify the traversals, but the sample transport only uses order. -/
public theorem sampled_turn_reparametrization (n : ℕ) :
    let arc := sampledBending (n := n) false (0 : ℝ) 1
    let closed := sampledBending (n := n) true (0 : ℝ) 1
    (∀ v, arc (fun _ ↦ v) = 0 ∧ closed (fun _ ↦ v) = 0) ∧
    (∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → sampledTurn true [x, y] = 2 * Real.pi) ∧
    (∀ (f : ℝ → EuclideanSpace ℝ (Fin n)) (φ : ℝ ≃o ℝ),
      ContinuousOn f (Icc 0 1) → φ 0 = 0 → φ 1 = 1 →
      arc (f ∘ φ) = arc f ∧ (f 0 = f 1 → closed (f ∘ φ) = closed f)) := by
  intro arc closed
  refine ⟨fun v ↦ ⟨sampledBending_const _ _ _ v, sampledBending_const _ _ _ v⟩,
    fun _ _ h ↦ sampledTurn_pair h, ?_⟩
  intro f φ _hf h₀ h₁
  have eq (c : Bool) := sampledBending_comp c 0 1 f φ
  simp only [h₀, h₁] at eq
  exact ⟨eq false, fun _ ↦ eq true⟩

end MathlibExt
