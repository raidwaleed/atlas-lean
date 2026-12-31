/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphBurningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GRAPH BURNING belongs to NP

A graph with at least one vertex can be burned in `k` rounds exactly when its vertices have burn
times below `k` such that the *ignitions*, the vertices with no neighbour that burns strictly
earlier, burn at pairwise distinct times. Every other vertex catches fire from a neighbour.

Both the vertex count `n` and the number of rounds `k` are binary. Listing all vertices or
all rounds could therefore cost exponentially many bits. Instead the certificate lists burn times
for the endpoints of the edges only. The verifier checks that the instance is well formed, that
these times are below `k`, and that the ignitions among the endpoints have distinct times. Every
other vertex is isolated, so it is an ignition too. For these the verifier only counts: the isolated
vertices and the ignitions among the endpoints must number at most `k` together, which leaves an
unused round for each isolated vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphBurning

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

-- The endpoints of the edges, each listed once.
private def ends (E : Edges) : List ℕ := (E.map Prod.fst ++ E.map Prod.snd).dedup

-- The time of the endpoint `v`: the entry of `T` at its position among the endpoints, or zero when
-- `T` is too short.
private def time (E : Edges) (T : List ℕ) (v : ℕ) : ℕ := T.getD ((ends E).idxOf v) 0

-- The endpoints with no neighbour that burns strictly earlier.
private def ignitions (E : Edges) (T : List ℕ) : List ℕ :=
  (ends E).filter fun v =>
    ¬∃ u ∈ ends E, ((v, u) ∈ E ∨ (u, v) ∈ E) ∧ time E T u < time E T v

-- The check of a list `T` of burn times for the endpoints.
private def Check (i : GraphBurningInstance) (T : List ℕ) : Prop :=
  WellFormed i ∧ (∀ v ∈ ends i.2.1, time i.2.1 T v < i.2.2) ∧
    ((ignitions i.2.1 T).map fun v => time i.2.1 T v).Nodup ∧
    i.1 - (ends i.2.1).length + (ignitions i.2.1 T).length ≤ i.2.2

private instance instDecidableCheck (i : GraphBurningInstance) (T : List ℕ) :
    Decidable (Check i T) := by
  unfold Check WellFormed
  infer_instance

/-! ### Burn times -/

/-- A graph `G` on at least one vertex can be burned in `k` rounds exactly when its vertices have
times below `k` that are pairwise distinct on the vertices with no strictly earlier neighbour. -/
private theorem feasible_iff {n k : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (∃ x : Fin k → Fin n, ∀ v, ∃ j : Fin k, G.edist (x j) v ≤ ((k - 1 - j.val : ℕ) : ℕ∞)) ↔
      ∃ t : Fin n → ℕ, (∀ v, t v < k) ∧ Set.InjOn t {v | ¬∃ u, G.Adj v u ∧ t u < t v} := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have h (v : Fin n) : ∃ d, ∃ j : Fin k, ∃ w : G.Walk v (x j), j.val + w.length = d ∧ d < k := by
      obtain ⟨j, hj⟩ := hx v
      rw [SimpleGraph.edist_comm] at hj
      obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (hj.trans_lt (ENat.natCast_lt_top _)).ne
      rw [← hw, ENat.natCast_le_natCast] at hj
      exact ⟨_, j, w, rfl, by omega⟩
    have key (v : Fin n) (hv : ¬∃ u, G.Adj v u ∧ Nat.find (h u) < Nat.find (h v)) :
        ∃ j : Fin k, j.val = Nat.find (h v) ∧ x j = v := by
      obtain ⟨j, w, hw, hk⟩ := Nat.find_spec (h v)
      by_cases he : v = x j
      · have := Nat.find_min' (h v) ⟨j, .copy .nil rfl he, rfl, by simp⟩
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at this
        exact ⟨j, by omega, he.symm⟩
      · obtain ⟨u, hu, q, rfl⟩ := w.exists_eq_cons_of_ne he
        rw [SimpleGraph.Walk.length_cons] at hw
        have := Nat.find_min' (h u) ⟨j, q, rfl, by omega⟩
        exact absurd ⟨u, hu, by omega⟩ hv
    refine ⟨fun v => Nat.find (h v), fun v => ?_, fun v hv u hu he => ?_⟩
    · obtain ⟨_, _, _, hk⟩ := Nat.find_spec (h v)
      exact hk
    · obtain ⟨j, hj, rfl⟩ := key v hv
      obtain ⟨l, hl, rfl⟩ := key u hu
      exact congrArg x (Fin.ext (hj.trans (he.trans hl.symm)))
  · rintro ⟨t, ht, hi⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let x (j : Fin k) := Function.invFunOn t {v | ¬∃ u, G.Adj v u ∧ t u < t v} j
    have reach (d : ℕ) : ∀ v, t v = d →
        ∃ j : Fin k, ∃ w : G.Walk v (x j), j.val + w.length ≤ d := by
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        rintro v rfl
        by_cases hv : ∃ u, G.Adj v u ∧ t u < t v
        · obtain ⟨u, hu, hlt⟩ := hv
          obtain ⟨j, w, hw⟩ := ih _ hlt u rfl
          exact ⟨j, .cons hu w, by rw [SimpleGraph.Walk.length_cons]; omega⟩
        · exact ⟨⟨t v, ht v⟩, .copy .nil rfl (hi.leftInvOn_invFunOn hv).symm, by simp⟩
    refine ⟨x, fun v => ?_⟩
    obtain ⟨j, w, hw⟩ := reach _ v rfl
    have := ht v
    refine ⟨j, ?_⟩
    rw [SimpleGraph.edist_comm]
    exact w.edist_le.trans (ENat.natCast_le_natCast.mpr (by omega))

private theorem mem_ends {E : Edges} {v : ℕ} : v ∈ ends E ↔ ∃ u, (v, u) ∈ E ∨ (u, v) ∈ E := by
  simp [ends, exists_or]

private theorem ends_lt {n k : ℕ} {E : Edges} (hw : WellFormed (n, E, k)) {v : ℕ}
    (hv : v ∈ ends E) : v < n := by
  obtain ⟨u, h | h⟩ := mem_ends.mp hv
  · exact (hw.1.2 _ h).1
  · exact (hw.1.2 _ h).2.1

-- If the instance is well formed and `t` agrees with the listed times on the endpoints, then a
-- vertex has no strictly earlier neighbour exactly when it is isolated or a listed ignition.
private theorem source_iff {n k : ℕ} {E : Edges} {T : List ℕ} {t : Fin n → ℕ}
    (hw : WellFormed (n, E, k)) (ht : ∀ v : Fin n, v.val ∈ ends E → time E T v = t v) (v : Fin n) :
    (¬∃ u, (Graph (n, E, k)).Adj v u ∧ t u < t v) ↔
      (v.val ∈ ends E → v.val ∈ ignitions E T) := by
  have adj (u : Fin n) : (Graph (n, E, k)).Adj v u ↔
      v ≠ u ∧ ((v.val, u.val) ∈ E ∨ (u.val, v.val) ∈ E) := Iff.rfl
  simp only [ignitions, List.mem_filter, decide_eq_true_eq, adj]
  constructor
  · intro h hv
    refine ⟨hv, fun ⟨u, hu, he, hlt⟩ => ?_⟩
    have hu' := ends_lt hw hu
    rw [ht v hv, ht ⟨u, hu'⟩ hu] at hlt
    exact h ⟨⟨u, hu'⟩, ⟨fun h => hlt.ne (congrArg t h.symm), he⟩, hlt⟩
  · rintro h ⟨u, ⟨-, he⟩, hlt⟩
    have hv := mem_ends.mpr ⟨_, he⟩
    have hu := mem_ends.mpr ⟨_, he.symm⟩
    exact (h hv).2 ⟨u, hu, he, by rwa [ht v hv, ht u hu]⟩

private theorem card_isolated {n k : ℕ} {E : Edges} (hw : WellFormed (n, E, k)) :
    (Finset.range n \ (ends E).toFinset).card = n - (ends E).length := by
  rw [Finset.card_sdiff_of_subset fun v hv => Finset.mem_range.mpr
    (ends_lt hw (List.mem_toFinset.mp hv)), Finset.card_range, ends,
    List.toFinset_card_of_nodup (List.nodup_dedup _)]

/-! ### Soundness and completeness -/

private theorem sound {i : GraphBurningInstance} {T : List ℕ} (h : Check i T) :
    WellFormed i ∧ GraphBurningFeasible i := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hw, ht, hd, hc⟩ := h
  refine ⟨hw, (feasible_iff hw.2.1 _).mpr ?_⟩
  -- Inject the isolated vertices into the rounds without a listed ignition.
  let U := Finset.range n \ (ends E).toFinset
  let Z := Finset.range k \ ((ignitions E T).map (time E T)).toFinset
  have hcard : U.card ≤ Z.card := by
    have h₁ := Finset.le_card_sdiff ((ignitions E T).map (time E T)).toFinset (Finset.range k)
    rw [List.toFinset_card_of_nodup hd, List.length_map, Finset.card_range] at h₁
    rw [card_isolated hw]
    exact (Nat.le_sub_of_add_le hc).trans h₁
  obtain ⟨f, hf, hi⟩ := U.finite_toSet.exists_injOn_of_encard_le (t := (Z : Set ℕ)) (by
    simpa only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] using hcard)
  have hU (v : Fin n) (hv : v.val ∉ ends E) : v.val ∈ (U : Set ℕ) := by simp [U, hv]
  have hZ (v : Fin n) (hv : v.val ∉ ends E) :
      f v < k ∧ f v ∉ (ignitions E T).map (time E T) := by
    simpa [Z] using hf (hU v hv)
  refine ⟨fun v => if v.val ∈ ends E then time E T v else f v, fun v => ?_, fun v hv u hu he => ?_⟩
  · dsimp only
    split_ifs with h
    · exact ht v h
    · exact (hZ v h).1
  · have hs := source_iff (T := T) (t := fun v => if v.val ∈ ends E then time E T v else f v) hw
      (fun v h => (ite_eq_left h).symm)
    replace hv := (hs v).mp hv
    replace hu := (hs u).mp hu
    dsimp only at he
    split_ifs at he with h₁ h₂ h₂
    · exact Fin.ext (List.inj_on_of_nodup_map hd (hv h₁) (hu h₂) he)
    · exact absurd (List.mem_map.mpr ⟨_, hv h₁, he⟩) (hZ u h₂).2
    · exact absurd (List.mem_map.mpr ⟨_, hu h₂, he.symm⟩) (hZ v h₁).2
    · exact Fin.ext (hi (hU v h₁) (hU u h₂) he)

-- A well-formed instance that can be burned has an accepted list of times whose encoding is at most
-- twice as long as the square of the length of the encoded instance.
private theorem complete {i : GraphBurningInstance} (hw : WellFormed i)
    (hf : GraphBurningFeasible i) :
    ∃ T, Check i T ∧ (bitEncode T).length ≤ 2 * (bitEncode i).length ^ 2 := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨t, ht, hi⟩ := (feasible_iff hw.2.1 _).mp hf
  let s (v : ℕ) := if h : v < n then t ⟨v, h⟩ else 0
  let T := (ends E).map s
  have hT {v : ℕ} (hv : v ∈ ends E) : time E T v = s v := by
    have := List.idxOf_lt_length_of_mem hv
    rw [time, List.getD_eq_getElem _ _ (by simpa [T] using this)]
    simp [T]
  have hs := source_iff (T := T) (t := t) hw fun v hv => (hT hv).trans (dite_eq_left v.isLt)
  have mem {v : ℕ} (hv : v ∈ ignitions E T) : v ∈ ends E := List.mem_of_mem_filter hv
  let U := Finset.range n \ (ends E).toFinset
  let D := U ∪ (ignitions E T).toFinset
  have hD {v : ℕ} (hv : v ∈ D) :
      ∃ h : v < n, ¬∃ u, (Graph (n, E, k)).Adj ⟨v, h⟩ u ∧ t u < t ⟨v, h⟩ := by
    simp only [D, U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hv
    have h : v < n := hv.elim And.left fun h => ends_lt hw (mem h)
    exact ⟨h, (hs ⟨v, h⟩).mpr fun he => hv.resolve_left fun h => h.2 he⟩
  have inj : Set.InjOn s D := fun v hv u hu he => by
    obtain ⟨h₁, hv⟩ := hD hv
    obtain ⟨h₂, hu⟩ := hD hu
    simp only [s, h₁, h₂, ↓reduceDIte] at he
    exact congrArg Fin.val (hi hv hu he)
  have hsk {v : ℕ} (h : v < n) : s v < k := by simp [s, h, ht]
  refine ⟨T, ⟨hw, fun v hv => ?_, List.Nodup.map_on (fun v hv u hu he => ?_)
    ((List.nodup_dedup _).filter _), ?_⟩, ?_⟩
  · exact (hT hv).trans_lt (hsk (ends_lt hw hv))
  · rw [hT (mem hv), hT (mem hu)] at he
    exact inj (by simp [D, hv]) (by simp [D, hu]) he
  · have hc := Finset.card_le_card_of_injOn (t := Finset.range k) s
      (fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr (hsk (hD hv).1))) inj
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv hu =>
      (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr (mem (List.mem_toFinset.mp hu)))),
      card_isolated hw, Finset.card_range,
      List.toFinset_card_of_nodup (l := ignitions E T) ((List.nodup_dedup _).filter _)] at hc
  · have hl : T.length ≤ 2 * E.length := by
      rw [List.length_map]
      exact (List.dedup_sublist _).length_le.trans (by simp; omega)
    have hE := PolyRaw.length_le_encode_list E
    refine (list_nat_encode_length_le T k.size fun a ha => ?_).trans ?_
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le_size (hsk (ends_lt hw hv)).le
    · have hN : (bitEncode (n, E, k)).length =
          2 * n.size + 1 + (2 * (bitEncode E).length + 1 + k.size) := by
        simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
          BinaryNatEncoding.length_bitEncode]
      calc T.length * (2 * k.size + 1)
        _ ≤ (bitEncode (n, E, k)).length * (2 * (bitEncode (n, E, k)).length) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * (bitEncode (n, E, k)).length ^ 2 := by ring

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : GraphBurningInstance × List ℕ =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, ignitions, time, ends, ← List.dedup_eq_self, ne_eq, ↓decide_not,
    ↓Bool.decide_and, ↓Bool.decide_or, List.decide_forall_mem, ↓List.decide_exists_mem]
  fun_prop

/-- **GRAPH BURNING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphBurning_mem_NP : graphBurningDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := GraphBurningInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ GraphBurningFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (2 * Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := GraphBurningInstance) x <;> simp [graphBurningDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.GraphBurning
