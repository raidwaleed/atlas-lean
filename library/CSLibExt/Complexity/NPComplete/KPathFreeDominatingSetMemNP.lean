/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Membership in NP for directed k-PATH-FREE DOMINATING SET

For fixed `k ≥ 2`, the verifier checks well-formedness and reads a list of vertices excluded
from the proposed dominating set. Each listed vertex must be the target of an arc from an
unlisted vertex. In a well-formed instance with a dominating set containing no simple directed
path on `k` vertices, filtering the arc targets to those outside that set gives an accepted
witness whose encoding is no longer than the canonical instance encoding.

To search for a forbidden path, start at an arc source and extend along listed arcs, adding
each visited vertex to the exclusion list. The depth of this search is fixed before the input
is given. The separate reduction from SAT is in `KPathFreeDominatingSetHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open Kernel (KernelInstance Graph WellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Arcs := List (ℕ × ℕ)

/-! ### Bounded-depth search, with the visited vertices excluded -/

private def PathFrom (d : ℕ) (es : Arcs) (w : List ℕ) (u : ℕ) : Prop :=
  ∃ p : Fin (d + 1) → ℕ, p 0 = u ∧ Function.Injective p ∧ (∀ j, p j ∉ w) ∧
    ∀ j : Fin d, (p j.castSucc, p j.succ) ∈ es

private theorem pathFrom_succ (d : ℕ) (es : Arcs) (w : List ℕ) (u : ℕ) :
    PathFrom (d + 1) es w u ↔
      u ∉ w ∧ ∃ e ∈ es, e.1 = u ∧ PathFrom d es (u :: w) e.2 := by
  unfold PathFrom
  rw [Fin.exists_fin_succ_pi]
  simp only [Fin.cons_zero, Fin.cons_injective_iff, Set.mem_range, not_exists,
    List.mem_cons, not_or, forall_and]
  constructor
  · rintro ⟨_, p, rfl, ⟨hne, hi⟩, hm, hadj⟩
    rw [Fin.forall_fin_succ] at hadj hm
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc] at hadj hm
    exact ⟨hm.1, (_, p 0), hadj.1, rfl, p, rfl, hi, ⟨hne, hm.2⟩, hadj.2⟩
  · rintro ⟨hu, ⟨a, b⟩, he, ha, p, hb, hi, ⟨hne, hp⟩, ht⟩
    dsimp only at ha hb
    subst a b
    refine ⟨u, p, rfl, ⟨hne, hi⟩, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using And.intro hu hp
    · rw [Fin.forall_fin_succ]
      simpa only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]
        using And.intro he ht

-- `d` counts remaining arcs. Exclude the source before searching from the target.
private def search : ℕ → Arcs → List ℕ → ℕ → Bool
  | 0, _, w, u => !decide (u ∈ w)
  | d + 1, es, w, u => !decide (u ∈ w) && es.any fun e =>
      decide (e.1 = u) && search d es (u :: w) e.2

@[local fun_prop]
private theorem polySearch (d : ℕ) {α : Type} [BitstringEncoding α]
    {es : α → Arcs} {w : α → List ℕ} {u : α → ℕ} (he : PolyRaw es) (hw : PolyRaw w)
    (hu : PolyRaw u) : PolyRaw (fun x => search d (es x) (w x) (u x)) := by
  induction d generalizing α with
  | zero => simp only [search]; fun_prop
  | succ d ih => simp only [search]; fun_prop

private theorem search_iff (d : ℕ) (es : Arcs) (w : List ℕ) (u : ℕ) :
    search d es w u = true ↔ PathFrom d es w u := by
  induction d generalizing w u with
  | zero =>
    rw [search, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h => ⟨fun _ => u, rfl, fun i j _ => by omega, fun _ => h, Fin.elim0⟩,
      fun ⟨p, hp, _, h, _⟩ => hp ▸ h 0⟩
  | succ d ih =>
    simp only [search, pathFrom_succ, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq, ih]

private def chosen (n : ℕ) (w : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => v.val ∉ w

private theorem mem_chosen {n : ℕ} {w : List ℕ} {v : Fin n} :
    v ∈ chosen n w ↔ v.val ∉ w := by simp [chosen]

private def forbidden (k : ℕ) (es : Arcs) (w : List ℕ) : Bool :=
  es.any fun e => search (k - 1) es w e.1

private theorem forbidden_iff {k : ℕ} (hk : 2 ≤ k) {i : KernelInstance} (hi : WellFormed i)
    (w : List ℕ) : forbidden k i.2 w = true ↔ HasPathIn (Graph i) (chosen i.1 w) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [forbidden, List.any_eq_true, search_iff]
  constructor
  · rintro ⟨e, he, p, hp, hinj, hmem, hadj⟩
    have bound (j : Fin (d + 2)) : p j < i.1 := by
      cases j using Fin.cases with
      | zero => rw [hp]; exact (hi.2 e he).1
      | succ j => exact (hi.2 _ (hadj j)).2.1
    refine ⟨fun j => ⟨p j, bound j⟩, fun _ _ h => hinj (congrArg Fin.val h),
      fun j => mem_chosen.mpr (hmem j), fun j hj => ?_⟩
    exact hadj ⟨j.val, Nat.lt_of_succ_lt_succ hj⟩
  · rintro ⟨p, hinj, hmem, hadj⟩
    refine ⟨_, hadj 0 (by simp), fun j => (p j).val, rfl, Fin.val_injective.comp hinj,
      fun j => mem_chosen.mp (hmem j), fun j => ?_⟩
    exact hadj j.castSucc (Nat.succ_lt_succ j.isLt)

/-! ### Domination and the certificate bound -/

private def certificate (i : KernelInstance) (S : Finset (Fin i.1)) : List ℕ :=
  (i.2.map Prod.snd).filter fun v => decide (v ∉ S.image Fin.val)

open Cslib.Complexity.PolyTimeKit in
private theorem short (i : KernelInstance) (S : Finset (Fin i.1)) :
    (bitEncode (certificate i S)).length ≤ (bitEncode i).length := by
  have hs : (certificate i S).Sublist (i.2.map Prod.snd) := List.filter_sublist
  refine (length_bitEncode_sublist hs).trans ?_
  rw [length_bitEncode_prod i]
  refine le_trans ?_ (Nat.le_add_left _ _)
  induction i.2 with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [List.map_cons, length_bitEncode_cons, length_bitEncode_cons, length_bitEncode_prod e]
    omega

private theorem certificate_spec {i : KernelInstance} {S : Finset (Fin i.1)}
    (hi : WellFormed i) (hd : ∀ y ∉ S, ∃ x ∈ S, (Graph i).Adj x y) :
    chosen i.1 (certificate i S) = S ∧
      ∀ v ∈ certificate i S, ∃ e ∈ i.2, e.2 = v ∧ e.1 ∉ certificate i S := by
  have hmem (y : Fin i.1) : y.val ∈ certificate i S ↔ y ∉ S := by
    simp only [certificate, List.mem_filter, List.mem_map, decide_eq_true_eq,
      Finset.mem_image, Fin.val_inj, exists_eq_right]
    exact ⟨And.right, fun hy => ⟨by obtain ⟨x, _, h⟩ := hd y hy; exact ⟨_, h, rfl⟩, hy⟩⟩
  constructor
  · ext y
    simp [mem_chosen, hmem]
  · intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hv).1
    have hb : e.2 < i.1 := (hi.2 e he).2.1
    obtain ⟨x, hx, ha⟩ := hd ⟨e.2, hb⟩ ((hmem _).mp hv)
    exact ⟨_, ha, rfl, fun h => (hmem x).mp h hx⟩

/-! ### The verifier on decoded inputs -/

private def verify (k : ℕ) (z : KernelInstance × List ℕ) : Bool :=
  let (i, w) := z
  decide (i.2.dedup = i.2) &&
    (i.2.all fun e => decide (e.1 < i.1 ∧ e.2 < i.1) && !decide (e.1 = e.2)) &&
    (w.all fun v => i.2.any fun e => decide (e.2 = v) && !decide (e.1 ∈ w)) &&
    !forbidden k i.2 w

private theorem polyVerify (k : ℕ) : PolyRaw (verify k) := by
  unfold verify forbidden
  fun_prop

private theorem verify_iff (k : ℕ) (i : KernelInstance) (w : List ℕ) :
    verify k (i, w) = true ↔ WellFormed i ∧
      (∀ v ∈ w, ∃ e ∈ i.2, e.2 = v ∧ e.1 ∉ w) ∧ ¬ forbidden k i.2 w = true := by
  simp only [verify, WellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.dedup_eq_self, List.all_eq_true, List.any_eq_true, Bool.eq_false_iff, ne_eq, and_assoc]

/-- **k-PATH-FREE DOMINATING SET belongs to NP for every fixed `k ≥ 2`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem kPathFreeDominatingSet_mem_NP (k : ℕ) (_hk : 2 ≤ k) :
    kPathFreeDominatingSetDec k ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ KPathFreeDominatingSetFeasible k i)
    (fun x => ?_) (polyVerify k) ?_ Polynomial.X ?_
  · cases hx : bitDecode (α := KernelInstance) x <;> simp [kPathFreeDominatingSetDec, hx]
  · intro i w h
    obtain ⟨hi, hc, hp⟩ := (verify_iff k i w).mp h
    refine ⟨hi, chosen i.1 w, ?_, mt (forbidden_iff _hk hi w).mpr hp⟩
    intro y hy
    have hy' : y.val ∈ w := by simpa [mem_chosen] using hy
    obtain ⟨e, hem, htar, hsrc⟩ := hc _ hy'
    refine ⟨⟨e.1, (hi.2 _ hem).1⟩, mem_chosen.mpr hsrc, ?_⟩
    change (e.1, y.val) ∈ i.2
    rwa [← htar, Prod.mk.eta]
  · rintro i ⟨hi, S, hd, hp⟩
    obtain ⟨hs, hc⟩ := certificate_spec hi hd
    refine ⟨certificate i S, (verify_iff _ _ _).mpr ⟨hi, hc, ?_⟩, by simpa using short i S⟩
    exact fun h => hp (hs ▸ (forbidden_iff _hk hi _).mp h)

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
