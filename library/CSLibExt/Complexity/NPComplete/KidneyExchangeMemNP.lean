/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KidneyExchangeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# KIDNEY EXCHANGE belongs to NP

A certificate lists `n` selected arcs with distinct tails, and, for each tail `v`, the internal
vertices of a nonempty return walk from `v` along the selected arcs. Each walk takes at most `L`
steps. The arcs define a function on the vertices, and every vertex is periodic, so this function
is a permutation. Conversely, the first return under a feasible permutation gives each walk.

All loops range over explicit lists, not the binary numbers `n` and `L`. A yes-instance has at
least `n` arcs, so even listing a walk for every vertex costs only polynomially many bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Certificate := List (ℕ × ℕ) × List (List ℕ)

/-- The walk from `a` through `W` to `b` uses only arcs of `F`. -/
private def steps (F : List (ℕ × ℕ)) (a b : ℕ) (W : List ℕ) : Bool :=
  ((a :: W).zip (W ++ [b])).all fun e => decide (e ∈ F)

/-- The decoded certificate conditions, including well-formedness of the input. -/
private def Valid (i : KidneyExchangeInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ c.1.length = i.1 ∧ (c.1.map Prod.fst).Nodup ∧ c.1 ⊆ i.2.1 ∧
    c.1.length = c.2.length ∧ ∀ p ∈ c.1.zip c.2,
      p.2.length + 1 ≤ i.2.2 ∧ steps c.1 p.1.1 p.1.1 p.2 = true

private theorem steps_cons (F : List (ℕ × ℕ)) (a b z : ℕ) (W : List ℕ) :
    steps F a b (z :: W) = true ↔ (a, z) ∈ F ∧ steps F z b W = true := by
  simp [steps]

private theorem iterate_of_steps {n : ℕ} {F : List (ℕ × ℕ)} {f : Fin n → Fin n}
    (hf : ∀ v : Fin n, ∀ y, (v.val, y) ∈ F → (f v).val = y)
    {v : Fin n} {b : ℕ} {W : List ℕ} (h : steps F v.val b W = true) :
    (f^[W.length + 1] v).val = b := by
  induction W generalizing v with
  | nil => exact hf v b (by simpa [steps] using h)
  | cons z W ih =>
    obtain ⟨hz, hw⟩ := (steps_cons ..).mp h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih (v := f v) (by rw [hf v z hz]; exact hw)

private theorem valid_sound {i : KidneyExchangeInstance} {c : Certificate} (hc : Valid i c) :
    WellFormed i ∧ KidneyExchangeFeasible i := by
  classical
  obtain ⟨hw, hn, hd, hsub, hlen, hwalk⟩ := hc
  have hset : (c.1.map Prod.fst).toFinset = Finset.range i.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (hw.2.1 e (hsub he)).1
    · simp [List.toFinset_card_of_nodup hd, hn]
  have htotal (v : Fin i.1) : ∃ u : Fin i.1, (v.val, u.val) ∈ c.1 := by
    have hv : v.val ∈ (c.1.map Prod.fst).toFinset := by rw [hset]; exact Finset.mem_range.mpr v.isLt
    obtain ⟨⟨a, b⟩, he, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨⟨b, (hw.2.1 _ (hsub he)).2.1⟩, by rw [← ha]; exact he⟩
  choose f hf using htotal
  have hfun (v : Fin i.1) (y : ℕ) (hy : (v.val, y) ∈ c.1) : (f v).val = y :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hd (hf v) hy rfl)
  have hper (v : Fin i.1) : ∃ k > 0, k ≤ i.2.2 ∧ Function.IsPeriodicPt f k v := by
    have hm : (v.val, (f v).val) ∈ (c.1.zip c.2).map Prod.fst := by
      rw [List.map_fst_zip hlen.le]
      exact hf v
    obtain ⟨⟨e, W⟩, hp, he⟩ := List.mem_map.mp hm
    change e = _ at he
    subst e
    obtain ⟨hk, hs⟩ := hwalk _ hp
    exact ⟨W.length + 1, Nat.succ_pos _, hk, Fin.ext (iterate_of_steps hfun hs)⟩
  have hinj : Function.Injective f := by
    apply Function.injective_iff_periodicPts_eq_univ.mpr
    refine Set.eq_univ_iff_forall.mpr fun v => ?_
    obtain ⟨_, hk, _, hp⟩ := hper v
    exact Function.mk_mem_periodicPts hk hp
  have hbij : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨hw, Equiv.ofBijective f hbij, fun v => ?_⟩
  obtain ⟨_, hk, hle, hp⟩ := hper v
  exact ⟨hsub (hf v), (hp.minimalPeriod_le hk).trans hle⟩

private theorem steps_of_iterate {n : ℕ} {F : List (ℕ × ℕ)} {f : Fin n → Fin n}
    (hf : ∀ v, (v.val, (f v).val) ∈ F) (k : ℕ) (v : Fin n) :
    ∃ W : List ℕ, W.length = k ∧ (∀ z ∈ W, z < n) ∧
      steps F v.val (f^[k + 1] v).val W = true := by
  induction k generalizing v with
  | zero => exact ⟨[], rfl, by simp, by simpa [steps] using hf v⟩
  | succ k ih =>
    obtain ⟨W, hlen, hlt, hs⟩ := ih (f v)
    refine ⟨(f v).val :: W, by simp [hlen], List.forall_mem_cons.mpr ⟨(f v).isLt, hlt⟩, ?_⟩
    rw [steps_cons, Function.iterate_succ_apply]
    exact ⟨hf v, hs⟩

private theorem valid_complete {i : KidneyExchangeInstance} (hw : WellFormed i)
    (h : KidneyExchangeFeasible i) : ∃ c, Valid i c ∧
      ∀ W ∈ c.2, W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1 := by
  obtain ⟨σ, hσ⟩ := h
  let arc (v : Fin i.1) := (v.val, (σ v).val)
  let F := (List.finRange i.1).map arc
  have hf (v : Fin i.1) : (v.val, (σ v).val) ∈ F := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have hwit (v : Fin i.1) : ∃ W : List ℕ, (W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1) ∧
      W.length + 1 ≤ i.2.2 ∧ steps F v.val v.val W = true := by
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
    have hle : Function.minimalPeriod σ v ≤ i.1 := by
      simpa using (Function.minimalPeriod_le_card (f := σ) (x := v))
    obtain ⟨W, hlen, hlt, hs⟩ := steps_of_iterate (f := σ) hf (Function.minimalPeriod σ v - 1) v
    rw [Nat.sub_add_cancel hpos, Function.iterate_minimalPeriod] at hs
    have := (hσ v).2
    exact ⟨W, ⟨by omega, hlt⟩, by omega, hs⟩
  choose g hg using hwit
  refine ⟨(F, (List.finRange i.1).map g), ⟨hw, by simp [F], ?_, ?_, by simp [F], ?_⟩, ?_⟩
  · change ((List.finRange i.1).map arc |>.map Prod.fst).Nodup
    rw [List.map_map]
    exact (List.nodup_finRange _).map
      (show Function.Injective (Prod.fst ∘ arc) from Fin.val_injective)
  · intro e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact (hσ v).1
  · change ∀ p ∈ ((List.finRange i.1).map arc).zip ((List.finRange i.1).map g), _
    rw [List.zip_map']
    intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact (hg v).2
  · intro W hW
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hW
    exact (hg v).1

/-! ### Polynomial running time and certificate size -/

private instance instDecidableValid (i : KidneyExchangeInstance) (c : Certificate) :
    Decidable (Valid i c) := by
  unfold Valid WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyVerify :
    PolyRaw (fun p : KidneyExchangeInstance × Certificate => decide (Valid p.1 p.2)) := by
  simp only [Valid, WellFormed, steps, List.subset_def, ← List.dedup_eq_self, Bool.decide_and,
    List.decide_forall_mem, ne_eq, decide_not, Bool.decide_eq_true]
  fun_prop

private theorem certificate_bound {i : KidneyExchangeInstance} {c : Certificate} (hc : Valid i c)
    (hw : ∀ W ∈ c.2, W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1) :
    (bitEncode c).length ≤ 32 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨hi, hn, hd, hsub, hlen, _⟩ := hc
  have hle : i.1 ≤ (bitEncode i).length := by
    rw [← hn]
    exact ((List.Nodup.of_map _ hd).subperm hsub).length_le.trans
      (decoded_middle_list_length_le (bitDecode_bitEncode i))
  have hF := PolyRaw.length_encode_list_le c.1 (3 * i.1 + 1) fun e he => by
    obtain ⟨hu, hv, _⟩ := hi.2.1 e (hsub he)
    have hu' : e.1.size ≤ i.1 := Nat.size_le.mpr (hu.trans Nat.lt_two_pow_self)
    have hv' : e.2.size ≤ i.1 := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hW := PolyRaw.length_encode_list_le c.2 (i.1 * (2 * i.1 + 1)) fun W hm =>
    bounded_nat_list_encode_length_le W _ (hw W hm).1 (hw W hm).2
  rw [← hlen, hn] at hW
  rw [hn] at hF
  rw [PolyRaw.length_encode_prod]
  apply le_trans _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) 3))
  nlinarith

/-- **KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem kidneyExchange_mem_NP :
    kidneyExchangeDec ∈ Cslib.Complexity.NP := by
  have hE := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hE' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KidneyExchangeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hE polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hE' polyDecodable_nat))
    (polyCanonical_prod hE (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod hE' (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    ?_ polyVerify (fun _ _ h => valid_sound (of_decide_eq_true h))
    (Polynomial.C 32 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := KidneyExchangeInstance) x <;> simp [kidneyExchangeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hs⟩ := valid_complete hw hf
    exact ⟨c, decide_eq_true hc, by simpa using certificate_bound hc hs⟩

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
