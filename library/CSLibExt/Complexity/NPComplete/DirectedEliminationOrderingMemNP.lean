/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedEliminationOrderingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fintype

/-!
# DIRECTED ELIMINATION ORDERING belongs to NP

A yes-instance has an accepted certificate, consisting of ranks on input arc endpoints and a list
of at most `K` extra arcs, of encoded length at most `64 * (m + 1)^3`, where `m` is the length of
the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Paths

variable {n : ℕ} {G : Digraph (Fin n)} {f : Fin n → Fin n} {u w v : Fin n}

/-- A shortcut-closed relation containing the arcs contains every fill path. -/
private theorem propagate (hf : Function.Injective f) (P : Fin n → Fin n → Prop)
    (base : ∀ a b, G.Adj a b → P a b)
    (step : ∀ a b c, a ≠ c → f b < f a → f b < f c → P a b → P b c → P a c)
    (h : FillPath G f u v) : P u v := by
  obtain ⟨ws, hlt, hc, hd⟩ := h
  induction hlen : ws.length using Nat.strong_induction_on generalizing ws u v with
  | ind k ih =>
    by_cases he : ws = []
    · subst ws
      exact base u v hc.rel
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil ws he
    obtain ⟨w, hw, hm⟩ := ws.toFinset.exists_max_image f ⟨z, List.mem_toFinset.mpr hz⟩
    have hlow := lt_min_iff.mp (hlt w (List.mem_toFinset.mp hw))
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hw)
    rw [List.append_assoc, List.cons_append] at hc hd
    obtain ⟨hl, hr⟩ := List.isChain_cons_split.mp hc
    have huv : u ≠ v := by
      rintro rfl
      exact hd.notMem (by simp)
    have hd' : ((u :: l) ++ w :: (r ++ [v])).Nodup := hd
    have hdl : (u :: (l ++ [w])).Nodup := by
      rw [← List.cons_append, List.nodup_append]
      refine ⟨hd'.of_append_left, by simp, ?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact (List.nodup_append.mp hd').2.2 a ha b (by simp)
    have hdr := hd'.of_append_right
    have hmax (x) (hx : x ∈ l ++ w :: r) (hne : x ≠ w) : f x < f w :=
      lt_of_le_of_ne (hm x (List.mem_toFinset.mpr hx)) (hf.ne hne)
    simp only [List.length_append, List.length_cons] at hlen
    apply step u w v huv hlow.1 hlow.2
    · refine ih l.length (by omega) (ws := l) (fun x hx => ?_) hl hdl rfl
      have hxw := hmax x (by simp [hx]) (fun e => by
        subst x
        exact (List.nodup_append.mp hd').2.2 w (by simp [hx]) w (by simp) rfl)
      exact lt_min (hxw.trans hlow.1) hxw
    · refine ih r.length (by omega) (ws := r) (fun x hx => ?_) hr hdr rfl
      have hxw := hmax x (by simp [hx]) (fun e => by subst x; exact hdr.notMem (by simp [hx]))
      exact lt_min hxw (hxw.trans hlow.2)

/-- Erasing cycles preserves the bound on interior ranks. -/
private theorem shorten (huv : u ≠ v) (ws : List (Fin n))
    (hlt : ∀ x ∈ ws, f x < min (f u) (f v)) (hc : (u :: (ws ++ [v])).IsChain G.Adj) :
    FillPath G f u v := by
  let good (x : Fin n) := x = v ∨ f x < min (f u) (f v)
  let rel (a b : Fin n) := G.Adj a b ∧ good b
  have hr : (u :: (ws ++ [v])).IsChain rel := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b s t he
    refine ⟨List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he, ?_⟩
    have hb : b ∈ (u :: (ws ++ [v])).tail := by
      rw [he]
      cases s <;> simp
    simp only [List.tail_cons, List.mem_append, List.mem_singleton] at hb
    exact hb.elim (fun h => Or.inr (hlt b h)) Or.inl
  have hft : (u :: (ws ++ [v])).IsChainFromTo rel u v :=
    ⟨hr, by simp, rfl, by simp [List.getLast_cons]⟩
  obtain ⟨l, hl, hd⟩ := hft.exists_nodup
  cases l with
  | nil => exact (hl.ne_nil rfl).elim
  | cons a l =>
    obtain rfl : a = u := hl.head_eq
    have hn : l ≠ [] := by
      rintro rfl
      exact huv hl.getLast_eq
    have he : l.dropLast ++ [v] = l := by
      have hv : l.getLast hn = v := (List.getLast_cons hn).symm.trans hl.getLast_eq
      rw [← hv, List.dropLast_append_getLast]
    refine ⟨l.dropLast, ?_, by rw [he]; exact hl.isChain.imp fun _ _ h => h.1, by rw [he]; exact hd⟩
    intro x hx
    have hx' := List.mem_of_mem_dropLast hx
    have hgood : x = a ∨ good x := hl.isChain.induction (fun y => y = a ∨ good y) _
      (fun _ _ h _ => Or.inr h.2) (fun _ => Or.inl rfl) x (List.mem_cons_of_mem _ hx')
    have hne : x ≠ v := (List.nodup_append.mp (he.symm ▸ hd.of_cons :
      (l.dropLast ++ [v]).Nodup)).2.2 x hx v (by simp)
    exact (hgood.resolve_left (by rintro rfl; exact hd.notMem hx')).resolve_left hne

private theorem shortcut (huv : u ≠ v) (hwu : f w < f u) (hwv : f w < f v)
    (h₁ : FillPath G f u w) (h₂ : FillPath G f w v) : FillPath G f u v := by
  obtain ⟨l, hl, hc, -⟩ := h₁
  obtain ⟨r, hr, hd, -⟩ := h₂
  refine shorten huv (l ++ w :: r) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (lt_min_iff.mp (hl x h)).2.trans (lt_min hwu hwv)
    rcases List.mem_cons.mp h with rfl | h
    · exact lt_min hwu hwv
    exact (lt_min_iff.mp (hr x h)).1.trans (lt_min hwu hwv)
  · rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
    exact ⟨hc, hd⟩

end Paths

local notation "Rows" => List (ℕ × ℕ)
local notation "Cert" => (Rows × Rows)

private def covered (R : Rows) (x : ℕ) : Prop := ∃ r ∈ R, r.1 = x

private def edge (E F : Rows) (x y : ℕ) : Prop := (x, y) ∈ E ∨ (x, y) ∈ F

/-- A certificate need only overestimate the extra arcs. The checks range over listed rows,
not over all vertex numbers below `n`. -/
private def Valid (i : DirectedEliminationOrderingInstance) (F R : Rows) : Prop :=
  WellFormed i ∧ F.length ≤ i.2.2 ∧
    (∀ e ∈ i.2.1, covered R e.1 ∧ covered R e.2) ∧
    (∀ r ∈ R, r.2 < i.1 ∧ ∀ s ∈ R, r.2 = s.2 → r.1 = s.1) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 ≠ c.1 → b.2 < a.2 → b.2 < c.2 →
      edge i.2.1 F a.1 b.1 → edge i.2.1 F b.1 c.1 → edge i.2.1 F a.1 c.1

/-- A permutation can assign a listed rank to every covered vertex. -/
private theorem extendRanks {n : ℕ} {R : Rows}
    (hr : ∀ r ∈ R, r.2 < n ∧ ∀ s ∈ R, r.2 = s.2 → r.1 = s.1) :
    ∃ f : Equiv.Perm (Fin n), ∀ x : Fin n, covered R x.val → (x.val, (f x).val) ∈ R := by
  let S := {x : Fin n // covered R x.val}
  have h : ∀ x : S, ∃ y : Fin n, (x.val.val, y.val) ∈ R := by
    intro x
    obtain ⟨r, hmem, he⟩ := x.property
    exact ⟨⟨r.2, (hr r hmem).1⟩, by rw [← he]; exact hmem⟩
  choose g hg using h
  have hi : Function.Injective g := fun x y hxy =>
    Subtype.ext (Fin.ext ((hr _ (hg x)).2 _ (hg y) (congrArg Fin.val hxy)))
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair (fun x : S => x.val) g Subtype.val_injective hi
  exact ⟨f, fun x hx => by rw [show f x = g ⟨x, hx⟩ from hf ⟨x, hx⟩]; exact hg ⟨x, hx⟩⟩

private theorem sound {i : DirectedEliminationOrderingInstance} {F R : Rows} (h : Valid i F R) :
    WellFormed i ∧ DirectedEliminationOrderingFeasible i := by
  obtain ⟨hw, hk, hc, hr, ht⟩ := h
  obtain ⟨f, hf⟩ := extendRanks hr
  refine ⟨hw, f, f.injective, ?_⟩
  let P (u v : Fin i.1) := covered R u.val ∧ covered R v.val ∧ edge i.2.1 F u.val v.val
  have hp : ∀ u v, FillPath (Graph i) f u v → P u v := by
    intro u v
    apply propagate f.injective P
    · intro a b hab
      exact ⟨(hc _ hab).1, (hc _ hab).2, Or.inl hab⟩
    · rintro a b c hne hba hbc ⟨ha, hb, hab⟩ ⟨-, hc', hbc'⟩
      exact ⟨ha, hc', ht _ (hf a ha) _ (hf b hb) _ (hf c hc') (Fin.val_injective.ne hne)
        hba hbc hab hbc'⟩
  refine le_trans ?_ ((Set.ncard_coe_finset F.toFinset).le.trans
    (F.toFinset_card_le.trans hk))
  refine Set.ncard_le_ncard_of_injOn (Prod.map Fin.val Fin.val) ?_
    (Fin.val_injective.prodMap Fin.val_injective).injOn
  intro p hmem
  exact List.mem_toFinset.mpr ((hp _ _ hmem.2).2.2.resolve_left hmem.1)

private def Small (i : DirectedEliminationOrderingInstance) (F R : Rows) : Prop :=
  F.length ≤ (2 * i.2.1.length) ^ 2 ∧ R.length ≤ 2 * i.2.1.length ∧
    (∀ e ∈ F, e.1 < i.1 ∧ e.2 < i.1) ∧ (∀ r ∈ R, r.1 < i.1 ∧ r.2 < i.1)

/-- Every well-formed feasible instance has a small valid certificate. -/
private theorem complete {i : DirectedEliminationOrderingInstance} (hw : WellFormed i)
    (h : DirectedEliminationOrderingFeasible i) : ∃ F R, Valid i F R ∧ Small i F R := by
  classical
  obtain ⟨f, hf, hk⟩ := h
  let E := i.2.1
  let V := E.map Prod.fst ++ E.map Prod.snd
  let S := {x : Fin i.1 | x.val ∈ V}
  let T := {p : Fin i.1 × Fin i.1 | ¬ (Graph i).Adj p.1 p.2 ∧ FillPath (Graph i) f p.1 p.2}
  let F := (Set.toFinite T).toFinset.toList.map (Prod.map Fin.val Fin.val)
  let R := (Set.toFinite S).toFinset.toList.map fun x => (x.val, (f x).val)
  have hF : ∀ u v : Fin i.1, (u.val, v.val) ∈ F ↔ (u, v) ∈ T := by
    intro u v
    change Prod.map Fin.val Fin.val (u, v) ∈ F ↔ _
    unfold F
    rw [List.mem_map_of_injective (Fin.val_injective.prodMap Fin.val_injective), Finset.mem_toList,
      Set.Finite.mem_toFinset]
  have hR (r) : r ∈ R ↔ ∃ x ∈ S, (x.val, (f x).val) = r := by simp [R, S]
  have hlenF : F.length = T.ncard := by simp [F, Set.ncard_eq_toFinset_card T]
  have hlenR : R.length = S.ncard := by simp [R, Set.ncard_eq_toFinset_card S]
  have hS : S.ncard ≤ 2 * E.length := by
    have hs := Set.ncard_le_ncard_of_injOn (s := S) (t := (V.toFinset : Set ℕ)) Fin.val
      (fun _ hx => List.mem_toFinset.mpr hx) Fin.val_injective.injOn
    rw [Set.ncard_coe_finset] at hs
    simpa [V, two_mul] using hs.trans V.toFinset_card_le
  have hends (e) (he : e ∈ E) : e.1 ∈ V ∧ e.2 ∈ V :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem he),
      List.mem_append_right _ (List.mem_map_of_mem he)⟩
  have hT : T ⊆ S ×ˢ S := by
    intro p hp
    exact propagate hf (fun a b => a ∈ S ∧ b ∈ S) (fun _ _ hab => hends _ hab)
      (fun _ _ _ _ _ _ hab hbc => ⟨hab.1, hbc.2⟩) hp.2
  have hadj (u v : Fin i.1) : edge E F u.val v.val ↔ FillPath (Graph i) f u v := by
    change ((Graph i).Adj u v ∨ (u.val, v.val) ∈ F) ↔ _
    rw [hF]
    constructor
    · rintro (ha | ht)
      · exact ⟨[], by simp, by simpa using ha, by
          have hne : u.val ≠ v.val := (hw.2 _ ha).2.2
          simp [show u ≠ v from fun h => hne (congrArg Fin.val h)]⟩
      · exact ht.2
    · intro hpath
      exact or_iff_not_imp_left.mpr fun hn => ⟨hn, hpath⟩
  refine ⟨F, R, ⟨hw, hlenF.le.trans hk, ?_, ?_, ?_⟩, ?_, hlenR.le.trans hS, ?_, ?_⟩
  · intro e he
    have cov (x : ℕ) (hx : x < i.1) (hmem : x ∈ V) : covered R x :=
      ⟨_, (hR _).mpr ⟨⟨x, hx⟩, hmem, rfl⟩, rfl⟩
    exact ⟨cov _ (hw.2 e he).1 (hends e he).1, cov _ (hw.2 e he).2.1 (hends e he).2⟩
  · intro r hr
    obtain ⟨x, -, rfl⟩ := (hR r).mp hr
    refine ⟨(f x).isLt, fun s hs => ?_⟩
    obtain ⟨y, -, rfl⟩ := (hR s).mp hs
    exact fun he => congrArg Fin.val (hf (Fin.ext he))
  · intro a ha b hb c hc
    obtain ⟨x, -, rfl⟩ := (hR a).mp ha
    obtain ⟨y, -, rfl⟩ := (hR b).mp hb
    obtain ⟨z, -, rfl⟩ := (hR c).mp hc
    intro hne hyx hyz hxy hyz'
    exact (hadj x z).mpr (shortcut (fun h => hne (congrArg Fin.val h)) hyx hyz
      ((hadj x y).mp hxy) ((hadj y z).mp hyz'))
  · rw [hlenF, sq]
    exact (Set.ncard_le_ncard hT).trans (Set.ncard_prod.le.trans (Nat.mul_le_mul hS hS))
  · intro e he
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact ⟨p.1.isLt, p.2.isLt⟩
  · intro r hr
    obtain ⟨x, -, rfl⟩ := (hR r).mp hr
    exact ⟨x.isLt, (f x).isLt⟩

/-! ### Polynomial running time and certificate length -/

private instance instDecidableEdge (E F : Rows) (x y : ℕ) : Decidable (edge E F x y) := by
  unfold edge
  infer_instance

private instance instDecidableValid (i : DirectedEliminationOrderingInstance) (F R : Rows) :
    Decidable (Valid i F R) := by
  unfold Valid WellFormed covered
  infer_instance

/-- The test of `Valid` on a decoded instance and a decoded certificate is raw polynomial-time. -/
private theorem polyValid : PolyRaw fun q : DirectedEliminationOrderingInstance × Cert =>
    decide (Valid q.1 q.2.1 q.2.2) := by
  simp only [Valid, WellFormed, covered, ← List.dedup_eq_self, ← not_lt, ne_eq, imp_iff_not_or,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  simp only [edge, Bool.decide_or]
  fun_prop

/-- If `Small i F R` holds, then the encoding of `(F, R)` has length at most `64 * (m + 1) ^ 3`,
where `m` is the length of the canonical encoding of `i`. -/
private theorem shortCert {i : DirectedEliminationOrderingInstance} {F R : Rows}
    (hs : Small i F R) :
    (bitEncode (F, R)).length ≤ 64 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨hF, hR, hf, hr⟩ := hs
  have hi := length_bitEncode_prod i
  have hi' := length_bitEncode_prod i.2
  have he := length_le_length_bitEncode i.2.1
  rw [BinaryNatEncoding.length_bitEncode] at hi
  generalize (bitEncode i).length = m at *
  have bound (L : Rows) (h : ∀ e ∈ L, e.1 < i.1 ∧ e.2 < i.1) :
      (bitEncode L).length ≤ L.length * (2 * (3 * m + 1) + 1) := by
    refine length_bitEncode_list_le fun e hmem => ?_
    have h₁ := Nat.size_le_size (h e hmem).1.le
    have h₂ := Nat.size_le_size (h e hmem).2.le
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have he' : 2 * i.2.1.length ≤ 2 * m := by omega
  have h₁ := (bound F hf).trans (Nat.mul_le_mul_right _
    (hF.trans (Nat.pow_le_pow_left he' 2)))
  have h₂ := (bound R hr).trans (Nat.mul_le_mul_right _ (hR.trans he'))
  rw [length_bitEncode_prod]
  nlinarith

/-- **DIRECTED ELIMINATION ORDERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem directedEliminationOrdering_mem_NP :
    directedEliminationOrderingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cr := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dr := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cr cn))
    (polyDecodable_prod dn (polyDecodable_prod dr dn)) (polyCanonical_prod cr cr)
    (polyDecodable_prod dr dr) (P := fun i => WellFormed i ∧ DirectedEliminationOrderingFeasible i)
    (fun x => ?_) polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (64 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · cases hx : bitDecode (α := DirectedEliminationOrderingInstance) x <;>
      simp [directedEliminationOrderingDec, hx]
  · obtain ⟨F, R, hv, hs⟩ := complete h.1 h.2
    exact ⟨(F, R), decide_eq_true hv, by simpa using shortCert hs⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedEliminationOrdering
