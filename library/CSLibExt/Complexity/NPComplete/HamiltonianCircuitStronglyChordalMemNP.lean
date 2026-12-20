/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitClawFreeMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedMemNP
import CSLibExt.Complexity.NPComplete.StronglyChordalSeparatingSets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# HAMILTONIAN CIRCUIT on strongly chordal graphs belongs to NP

The first part of the witness is one for HAMILTONIAN CYCLE (UNDIRECTED), checked by the verifier
of that problem. The second part lists all vertices once each. The third part lists pairs of
separating sets: each triple in the strong chordality criterion must have a suitable pair
somewhere in the list. Thus we need at most one pair per ordered triple, each set of size at
most the vertex count, itself bounded by twice the input length thanks to the circuit.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordal

open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)

@[expose] public section

/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT instance whose graph is
strongly chordal. -/
def WellFormed (i : HamiltonianCycleUndirectedInstance) : Prop :=
  HamiltonianCycleUndirected.WellFormed i ∧
    StronglyChordalSplitHamiltonianPath.IsStronglyChordal (Graph i)

open Classical in
/-- HAMILTONIAN CIRCUIT on strongly chordal graphs as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitStronglyChordalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianCycleUndirectedInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyLengthLe polySize)
open StronglyChordalSplitHamiltonianPath (IsStronglyChordal isStronglyChordal_iff_separating_sets)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := List ℕ × List ℕ
private abbrev Instance := HamiltonianCycleUndirectedInstance

/-! ### The certificate on decoded lists -/

private def Close (E : Edges) (x y : ℕ) : Prop := x = y ∨ (x, y) ∈ E ∨ (y, x) ∈ E

private def Rules (E : Edges) (V : List ℕ) (a b c : ℕ) (r : Row) : Prop :=
  a ∈ r.1 ∧ ∀ x ∈ V, ∀ y ∈ V,
    (x ∈ r.1 → (x = a ∨ ¬Close E x b) → Close E x y → y ∈ r.2) ∧
    (x ∈ r.2 → ¬Close E x c → Close E x y → y ∈ r.1) ∧
    (x ∈ r.2 ∨ (b = c ∧ x ∈ r.1) → Close E x c → Close E a x)

private def Checks (E : Edges) (V : List ℕ) (C : List Row) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, Close E a b → Close E b c → ∃ r ∈ C, Rules E V a b c r

/-- `V` lists the vertices `0, ..., n - 1` once each. -/
private def Lists (n : ℕ) (V : List ℕ) : Prop := V.Nodup ∧ V.length = n ∧ ∀ a ∈ V, a < n

private lemma checks_iff {i : Instance} {V : List ℕ} (hv : Lists i.1 V) (C : List Row) :
    Checks i.2 V C ↔
      let N := fun x y => x = y ∨ (Graph i).Adj x y
      ∀ a b c, N a b → N b c → ∃ r ∈ C, a.val ∈ r.1 ∧ ∀ x y,
        (x.val ∈ r.1 → (x = a ∨ ¬N x b) → N x y → y.val ∈ r.2) ∧
        (x.val ∈ r.2 → ¬N x c → N x y → y.val ∈ r.1) ∧
        (x.val ∈ r.2 ∨ (b = c ∧ x.val ∈ r.1) → N x c → N a x) := by
  have allV (P : ℕ → Prop) : (∀ a ∈ V, P a) ↔ ∀ a : Fin i.1, P a.val :=
    ⟨fun h a => h a (HamiltonianCircuitRegular.covers_vertices hv.1 hv.2.1 hv.2.2 a),
      fun h a ha => h ⟨a, hv.2.2 a ha⟩⟩
  have near (x y : Fin i.1) : Close i.2 x.val y.val ↔ x = y ∨ (Graph i).Adj x y := by
    change _ ↔ x = y ∨ x ≠ y ∧ ((x.val, y.val) ∈ i.2 ∨ (y.val, x.val) ∈ i.2)
    simp only [Close, Fin.val_inj]; tauto
  simp only [Checks, Rules, allV, near, Fin.val_inj]

private lemma checks_sound {i : Instance} {V : List ℕ} {C : List Row} (hv : Lists i.1 V)
    (hc : Checks i.2 V C) : IsStronglyChordal (Graph i) := by
  apply (isStronglyChordal_iff_separating_sets _).mpr
  intro _ a b c hab hbc
  obtain ⟨r, -, hr⟩ := (checks_iff hv C).mp hc a b c hab hbc
  exact ⟨fun x => x.val ∈ r.1, fun x => x.val ∈ r.2, hr⟩

open Classical in
private noncomputable def labels {n : ℕ} (P : Fin n → Prop) : List ℕ :=
  ((List.finRange n).filter fun x => decide (P x)).map Fin.val

private lemma mem_labels {n : ℕ} (P : Fin n → Prop) (x : Fin n) : x.val ∈ labels P ↔ P x := by
  simp [labels, List.mem_map, Fin.val_inj]

private lemma labels_short {n : ℕ} (P : Fin n → Prop) :
    (bitEncode (labels P)).length ≤ n * (2 * n + 1) := by
  apply bounded_nat_list_encode_length_le
  · rw [labels, List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange.le)
  · intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact x.isLt

private lemma checks_complete {i : Instance} {V : List ℕ} (hv : Lists i.1 V)
    (hc : IsStronglyChordal (Graph i)) :
    ∃ C, Checks i.2 V C ∧
      (bitEncode C).length ≤ i.1 ^ 3 * (6 * (i.1 * (2 * i.1 + 1)) + 3) := by
  classical
  let N := fun x y => x = y ∨ (Graph i).Adj x y
  have pick (a b c : Fin i.1) : ∃ S T : Fin i.1 → Prop, N a b → N b c → S a ∧ ∀ x y,
      (S x → (x = a ∨ ¬N x b) → N x y → T y) ∧
      (T x → ¬N x c → N x y → S y) ∧
      (T x ∨ (b = c ∧ S x) → N x c → N a x) := by
    by_cases h : N a b ∧ N b c
    · obtain ⟨S, T, hp⟩ := (isStronglyChordal_iff_separating_sets _).mp hc a b c h.1 h.2
      exact ⟨S, T, fun _ _ => hp⟩
    · exact ⟨fun _ => False, fun _ => False, fun ha hb => (h ⟨ha, hb⟩).elim⟩
  choose S T hST using pick
  let A := Fin i.1 × Fin i.1 × Fin i.1
  let row (p : A) := (labels (S p.1 p.2.1 p.2.2), labels (T p.1 p.2.1 p.2.2))
  let triples := (Finset.univ : Finset A).toList
  refine ⟨triples.map row, (checks_iff hv _).mpr ?_, ?_⟩
  · intro _ a b c hab hbc
    refine ⟨row (a, b, c), List.mem_map_of_mem (by simp [triples]), ?_⟩
    simpa only [row, mem_labels] using hST a b c hab hbc
  · have bound (L : List A) : (bitEncode (L.map row)).length ≤
        L.length * (6 * (i.1 * (2 * i.1 + 1)) + 3) := by
      induction L with
      | nil => rw [List.length_nil, Nat.zero_mul]; exact le_rfl
      | cons p L ih =>
        have hS := labels_short (S p.1 p.2.1 p.2.2)
        have hT := labels_short (T p.1 p.2.1 p.2.2)
        change (delimit (delimit (bitEncode (labels (S p.1 p.2.1 p.2.2))) ++
          bitEncode (labels (T p.1 p.2.1 p.2.2))) ++ bitEncode (L.map row)).length ≤ _
        rw [List.length_append, length_delimit, List.length_append, length_delimit,
          List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    simpa [triples, A, pow_succ, Nat.mul_assoc] using bound triples

/-! ### Membership -/

/-- A witness: one for the Hamiltonian circuit, the list of vertices, and the pairs of sets. -/
private abbrev Certificate := List Bool × List ℕ × List Row

/-- The check, for the verifier `R` of HAMILTONIAN CYCLE (UNDIRECTED) and the bound `p` on the
length of its witnesses. -/
private def Check (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (i : Instance)
    (c : Certificate) : Prop :=
  c.1.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, c.1) = true ∧
    Lists i.1 c.2.1 ∧ Checks i.2 c.2.1 c.2.2

private lemma decide_imp_eq (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
    decide (p → q) = (!decide p || decide q) := by
  by_cases p <;> by_cases q <;> simp_all

open Classical in
private lemma polyCheck (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) :
    PolyRaw fun z : Instance × Certificate => decide (Check p R z.1 z.2) := by
  have hz : PolyRaw fun z : Instance × Certificate => (bitEncode z.1, z.2.1) :=
    .pair (.comp .fst ⟨bitEncode, polyEncode, fun _ => rfl⟩)
      (.comp .snd .fst)
  have hl : PolyRaw fun z : Instance × Certificate =>
      decide (z.2.1.length ≤ p.eval (bitEncode z.1).length) :=
    (hz.comp (.of_bitsPair ((IsPolyTime.map_fst (polySize p)).comp polyLengthLe))).congr
      fun z => by simp
  have hv : PolyRaw fun z : Instance × Certificate => R (bitEncode z.1, z.2.1) :=
    hz.comp (.of_bitsPair hR)
  unfold Check Lists Checks Rules Close
  simp only [← List.dedup_eq_self, ↓List.decide_forall_mem, ↓List.decide_exists_mem,
    ↓decide_imp_eq, Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_eq_true]
  exact hl.and_comp (hv.and_comp (by fun_prop))

open Polynomial in
private noncomputable def witnessBound (p : Polynomial ℕ) : Polynomial ℕ :=
  let n := C 2 * X
  C 6 * p + C 2 * (n * (C 2 * n + 1)) + C 2 + n ^ 3 * (C 6 * (n * (C 2 * n + 1)) + C 3)

private lemma short {p : Polynomial ℕ} {i : Instance} {w : List Bool} {C : List Row}
    (hw : w.length ≤ p.eval (bitEncode i).length) (hf : HamiltonianCycleUndirectedFeasible i)
    (hc : (bitEncode C).length ≤ i.1 ^ 3 * (6 * (i.1 * (2 * i.1 + 1)) + 3)) :
    (bitEncode (w, List.range i.1, C)).length ≤
      (witnessBound p).eval (bitEncode i).length := by
  have hn : i.1 ≤ 2 * (bitEncode i).length :=
    (HamiltonianCircuitClawFree.vertices_le hf.1 hf.2).trans
      (Nat.mul_le_mul_left 2 (decoded_snd_list_length_le (bitDecode_bitEncode i)))
  have h₁ := PolyRaw.length_encode_list_le w 1 fun _ _ => le_rfl
  have h₂ := bounded_nat_list_encode_length_le (List.range i.1) i.1 (by simp) (by simp)
  have h₃ : i.1 * (2 * i.1 + 1) ≤
      2 * (bitEncode i).length * (2 * (2 * (bitEncode i).length) + 1) := by gcongr
  have h₄ := hc.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hn 3)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h₃) 3))
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, witnessBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

open Classical in
/-- **HAMILTONIAN CIRCUIT on strongly chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitStronglyChordal_mem_NP :
    hamiltonianCircuitStronglyChordalDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, spec⟩ := HamiltonianCycleUndirected.hamiltonianCycleUndirected_mem_NP
  have circuit (i : Instance) : HamiltonianCycleUndirected.WellFormed i ∧
      HamiltonianCycleUndirectedFeasible i ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) = true := by
    simpa [HamiltonianCycleUndirected.hamiltonianCycleUndirectedDec] using spec (bitEncode i)
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod cl (polyCanonical_list (polyCanonical_prod cl cl))))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod dl (polyDecodable_list (polyDecodable_prod dl dl)))) (fun x => ?_)
    (polyCheck p hR) (fun i c h => ?_) (witnessBound p) fun i ⟨⟨hw, hc⟩, hf⟩ => ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [hamiltonianCircuitStronglyChordalDec, hx]
  · obtain ⟨hb, hr, hv, hc⟩ := of_decide_eq_true h
    obtain ⟨hw, hf⟩ := (circuit i).mpr ⟨_, hb, hr⟩
    exact ⟨⟨hw, checks_sound hv hc⟩, hf⟩
  · obtain ⟨w, hb, hr⟩ := (circuit i).mp ⟨hw, hf⟩
    have hv : Lists i.1 (List.range i.1) := ⟨List.nodup_range, by simp, by simp⟩
    obtain ⟨C, hC, hs⟩ := checks_complete hv hc
    exact ⟨(w, List.range i.1, C), decide_eq_true ⟨hb, hr, hv, hC⟩, short hb hf hs⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordal
