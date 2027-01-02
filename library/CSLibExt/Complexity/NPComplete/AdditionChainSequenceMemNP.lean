/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AdditionChainSequenceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# ADDITION CHAIN FOR A SEQUENCE belongs to NP

A certificate is a list `S` of natural numbers, meant as the numbers of an addition chain in any
order, possibly repeated. The check `check i S` asks that the sequence `n₁, …, nₘ` is nonempty and
`K` is positive, that every entry of `S` is positive, that every `nᵢ` occurs in `S`, that every
entry of `S` is `1` or the sum of two entries of `S`, and that `S` has at most `K + 1` entries.
The distinct entries of a passing certificate, in increasing order, form an addition chain: an
entry `s = u + v` with `u, v ≥ 1` has `u, v < s`, so `u` and `v` come before `s`, and the least
entry is therefore `1`.

The bound `K` is written in binary, so a chain of length at most `K + 1` may be too long for a
certificate. Write `size n` for the number of binary digits of `n`. A well-formed yes-instance
passes the entries of its chain that are at most some `nᵢ` or, if that list is longer, the numbers
`⌊nᵢ / 2^k⌋` for `k < size nᵢ` and `2 ⌊nᵢ / 2^(k+1)⌋` for `k + 1 < size nᵢ` of the binary method,
at most `2 (size nᵢ - 1) + 1` numbers for each `nᵢ`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  addition chain, and a well-formed instance passes every list that passes the check apart from the
  bound (`Good`) and has at most `K + 1` entries.
* `exists_good`, `length_encode_le`: a well-formed yes-instance has such a list whose encoding has
  at most `N (N + 1)` bits, where `N` is the length of the encoding of `n₁, …, nₘ`.
* `polyCheck`: the check is computed in polynomial time from the canonical encoding of an instance
  and a certificate.
* `additionChainSequence_mem_NP`: ADDITION CHAIN FOR A SEQUENCE belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: the numbers of an addition chain, in any order and possibly repeated. -/
private abbrev Certificate := List ℕ

/-- A number `s` that is `1` or the sum of two numbers of `S`. -/
private def isStep (S : Certificate) (s : ℕ) : Bool :=
  decide (s = 1) || S.any fun u => S.any fun v => decide (u + v = s)

/-- The check of a certificate against a decoded instance. -/
private def check (i : AdditionChainSequenceInstance) (S : Certificate) : Bool :=
  !i.1.isEmpty && decide (0 < i.2) && S.all (fun s => decide (0 < s)) &&
    i.1.all (fun n => decide (n ∈ S)) && S.all (isStep S) && decide (S.length ≤ i.2 + 1)

attribute [local fun_prop] PolyRaw.le in
/-- The check is raw polynomial-time: a polynomial-time map on bit strings computes it from the
canonical encoding of an instance and a certificate. -/
private theorem polyCheck : PolyRaw fun z : AdditionChainSequenceInstance × Certificate =>
    check z.1 z.2 := by
  unfold check isStep
  fun_prop

/-- **Soundness.** A passing certificate gives a well-formed instance with an addition chain: the
distinct entries of the certificate in increasing order. -/
private theorem check_sound {i : AdditionChainSequenceInstance} {S : Certificate}
    (h : check i S = true) : WellFormed i ∧ AdditionChainSequenceFeasible i := by
  obtain ⟨ns, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hne, hK⟩, hpos⟩, hsub⟩, hstep⟩, hlen⟩ := h
  -- An entry `s ≠ 1` is the sum of two smaller entries.
  have hdecomp : ∀ s ∈ S, s = 1 ∨ ∃ u ∈ S, ∃ v ∈ S, u < s ∧ v < s ∧ u + v = s := by
    intro s hs
    have h := hstep s hs
    simp only [isStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h1 | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h1
    · have := hpos u hu
      have := hpos v hv
      exact Or.inr ⟨u, hu, v, hv, by omega, by omega, huv⟩
  set a := S.toFinset.sort
  have hsort : a.SortedLT := Finset.sortedLT_sort _
  have hmem : ∀ x, x ∈ a ↔ x ∈ S := fun x => by simp [a, Finset.mem_sort]
  have hidx : ∀ x ∈ S, ∃ j : Fin a.length, a[j] = x := fun x hx => by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((hmem x).mpr hx)
    exact ⟨j, by simpa using hj⟩
  have hlt : ∀ j k : Fin a.length, a[j] < a[k] → j < k := fun j k h =>
    hsort.strictMono_get.lt_iff_lt.mp (by simpa using h)
  have hlen' : 0 < a.length := by
    obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil ns hne
    exact List.length_pos_of_mem ((hmem n).mpr (hsub n hn))
  have hhead : a[0] = 1 := by
    rcases hdecomp _ ((hmem _).mp (List.getElem_mem hlen')) with h1 | ⟨u, hu, v, hv, hu', -, -⟩
    · exact h1
    · obtain ⟨j, rfl⟩ := hidx u hu
      have := hlt j ⟨0, hlen'⟩ hu'
      simp [Fin.lt_def] at this
  refine ⟨⟨hne, fun n hn => hpos n (hsub n hn), hK⟩, a, ⟨?_, hsort.pairwise, ?_⟩, ?_,
    fun n hn => (hmem n).mpr (hsub n hn)⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen', hhead]
  · intro i hi
    rcases hdecomp _ ((hmem _).mp (List.getElem_mem i.isLt)) with h1 | ⟨u, hu, v, hv, hu', hv', huv⟩
    · have h0 : a[(⟨0, hlen'⟩ : Fin a.length)] < a[i] := by
        simpa using hsort.strictMono_get (show (⟨0, hlen'⟩ : Fin a.length) < i from hi)
      simp only [Fin.getElem_fin] at h0 h1 ⊢
      omega
    · obtain ⟨j, rfl⟩ := hidx u hu
      obtain ⟨k, rfl⟩ := hidx v hv
      exact ⟨j, k, hlt j i (by simpa using hu'), hlt k i (by simpa using hv'),
        by simpa using huv.symm⟩
  · calc a.length = S.toFinset.card := Finset.length_sort _
      _ ≤ S.length := List.toFinset_card_le S
      _ ≤ K + 1 := hlen

/-! ### The certificate of a yes-instance -/

/-- The numbers of the binary method for `n`: `⌊n / 2^k⌋` for `k < size n`, and their doubles
`2 ⌊n / 2^(k+1)⌋` for `k + 1 < size n`. -/
private def binChain (n : ℕ) : List ℕ :=
  (List.range n.size).map (fun k => n / 2 ^ k) ++
    (List.range (n.size - 1)).map fun k => 2 * (n / 2 ^ (k + 1))

private theorem length_binChain_le (n : ℕ) : (binChain n).length ≤ 2 * (n.size - 1) + 1 := by
  simp [binChain]
  omega

private theorem div_two_pow_size_sub_one {n : ℕ} (hn : 0 < n) : n / 2 ^ (n.size - 1) = 1 := by
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h2 : n < 2 ^ n.size := Nat.lt_size_self n
  have h3 : 2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hp : 0 < 2 ^ (n.size - 1) := by positivity
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))
  · exact (Nat.one_le_div_iff hp).mpr h1

/-- For `n > 0`, the numbers of the binary method for `n` are positive and at most `n`, include
`n`, and are each `1` or the sum of two of them. -/
private theorem binChain_props {n : ℕ} (hn : 0 < n) :
    (∀ s ∈ binChain n, 0 < s ∧ s ≤ n) ∧ n ∈ binChain n ∧
      ∀ s ∈ binChain n, s = 1 ∨ ∃ u ∈ binChain n, ∃ v ∈ binChain n, u + v = s := by
  have hmem₁ : ∀ k < n.size, n / 2 ^ k ∈ binChain n := fun k hk => by
    simp only [binChain, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl ⟨k, hk, rfl⟩
  have hmem₂ : ∀ k, k + 1 < n.size → 2 * (n / 2 ^ (k + 1)) ∈ binChain n := fun k hk => by
    simp only [binChain, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨k, by omega, rfl⟩
  have hpos : ∀ k < n.size, 1 ≤ n / 2 ^ k := fun k hk =>
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.lt_size.mp hk)
  have hhalf : ∀ k, n / 2 ^ (k + 1) = n / 2 ^ k / 2 := fun k => by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  refine ⟨fun s hs' => ?_, ?_, fun s hs' => ?_⟩
  · simp only [binChain, List.mem_append, List.mem_map, List.mem_range] at hs'
    rcases hs' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · exact ⟨hpos k hk, Nat.div_le_self _ _⟩
    · have h1 := hpos (k + 1) (by omega)
      have h2 := Nat.mul_div_le (n / 2 ^ k) 2
      have h3 := Nat.div_le_self n (2 ^ k)
      rw [hhalf]
      rw [hhalf] at h1
      omega
  · simpa using hmem₁ 0 hs
  · simp only [binChain, List.mem_append, List.mem_map, List.mem_range] at hs'
    rcases hs' with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · by_cases h1 : n / 2 ^ k = 1
      · exact Or.inl h1
      · have h2 := hpos k hk
        have hk' : k + 1 < n.size := by
          refine Nat.lt_size.mpr ?_
          have h3 : 2 ≤ n / 2 ^ k := by omega
          have h4 := (Nat.le_div_iff_mul_le (by positivity)).mp h3
          rw [pow_succ]
          linarith
        have h5 := Nat.div_add_mod (n / 2 ^ k) 2
        rw [← hhalf] at h5
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h6 | h6
        · exact Or.inr ⟨_, hmem₁ (k + 1) hk', _, hmem₁ (k + 1) hk', by omega⟩
        · refine Or.inr ⟨_, hmem₂ k hk', _, hmem₁ (n.size - 1) (by omega), ?_⟩
          rw [div_two_pow_size_sub_one hn]
          omega
    · exact Or.inr ⟨_, hmem₁ (k + 1) (by omega), _, hmem₁ (k + 1) (by omega), by omega⟩

/-- A list `S` that passes the check on the targets `ns`, apart from the bound: its entries are
positive and each at most some target, it contains every target, and each entry is `1` or the sum
of two entries. -/
private def Good (ns S : List ℕ) : Prop :=
  (∀ s ∈ S, 0 < s ∧ ∃ n ∈ ns, s ≤ n) ∧ (∀ n ∈ ns, n ∈ S) ∧
    ∀ s ∈ S, s = 1 ∨ ∃ u ∈ S, ∃ v ∈ S, u + v = s

private theorem good_flatMap_binChain {ns : List ℕ} (hpos : ∀ n ∈ ns, 0 < n) :
    Good ns (ns.flatMap binChain) := by
  refine ⟨fun s hs => ?_, fun n hn => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨h1, h2⟩ := (binChain_props (hpos n hn)).1 s hs
    exact ⟨h1, n, hn, h2⟩
  · exact List.mem_flatMap.mpr ⟨n, hn, (binChain_props (hpos n hn)).2.1⟩
  · obtain ⟨n, hn, hs⟩ := List.mem_flatMap.mp hs
    rcases (binChain_props (hpos n hn)).2.2 s hs with h | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, List.mem_flatMap.mpr ⟨n, hn, hu⟩, v, List.mem_flatMap.mpr ⟨n, hn, hv⟩,
        huv⟩

private theorem length_flatMap_binChain_le (ns : List ℕ) :
    (ns.flatMap binChain).length ≤ (bitEncode ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have := length_binChain_le n
    rw [List.flatMap_cons, List.length_append, PolyTimeKit.length_bitEncode_cons,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem pos_of_isAdditionChain {a : List ℕ} (ha : IsAdditionChain a) {x : ℕ}
    (hx : x ∈ a) : 0 < x := by
  obtain ⟨hh, hp, -⟩ := ha
  match a, hh, hp, hx with
  | b :: l, hh, hp, hx =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.one_pos
    · exact Nat.zero_lt_one.trans (List.rel_of_pairwise_cons hp hx)

private theorem step_of_isAdditionChain {a : List ℕ} (ha : IsAdditionChain a) {x : ℕ}
    (hx : x ∈ a) : x = 1 ∨ ∃ u ∈ a, ∃ v ∈ a, u + v = x := by
  obtain ⟨hh, -, hsum⟩ := ha
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  by_cases hi : i.val = 0
  · left
    have hlen : 0 < a.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen, Option.some.injEq] at hh
    simpa [List.get_eq_getElem, hi] using hh
  · obtain ⟨j, k, -, -, he⟩ := hsum i (by omega)
    exact Or.inr ⟨a[j], List.getElem_mem _, a[k], List.getElem_mem _, by simpa using he.symm⟩

/-- The entries of an addition chain that are at most some target pass the check on the targets,
apart from the bound. -/
private theorem good_filter {ns a : List ℕ} (ha : IsAdditionChain a) (hmem : ∀ n ∈ ns, n ∈ a) :
    Good ns (a.filter fun e => ns.any fun n => decide (e ≤ n)) := by
  refine ⟨fun s hs => ?_, fun n hn => ?_, fun s hs => ?_⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hs
    exact ⟨pos_of_isAdditionChain ha hs.1, hs.2⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    exact ⟨hmem n hn, n, hn, le_rfl⟩
  · simp only [List.mem_filter, List.any_eq_true, decide_eq_true_eq] at hs ⊢
    obtain ⟨hsa, n, hn, hsn⟩ := hs
    rcases step_of_isAdditionChain ha hsa with h | ⟨u, hu, v, hv, huv⟩
    · exact Or.inl h
    · have := pos_of_isAdditionChain ha hu
      have := pos_of_isAdditionChain ha hv
      exact Or.inr ⟨u, ⟨hu, n, hn, by omega⟩, v, ⟨hv, n, hn, by omega⟩, huv⟩

/-- A well-formed yes-instance has a list that passes the check, apart from the bound, and whose
length is at most `K + 1` and at most the length of the encoding of the targets. -/
private theorem exists_good {i : AdditionChainSequenceInstance} (hw : WellFormed i)
    (hf : AdditionChainSequenceFeasible i) : ∃ S, Good i.1 S ∧ S.length ≤ i.2 + 1 ∧
      S.length ≤ (bitEncode i.1).length := by
  obtain ⟨ns, K⟩ := i
  obtain ⟨-, hpos, -⟩ := hw
  obtain ⟨a, ha, hlen, hmem⟩ := hf
  have hT := length_flatMap_binChain_le ns
  have hS := List.length_filter_le (fun e => ns.any fun n => decide (e ≤ n)) a
  by_cases h : (a.filter fun e => ns.any fun n => decide (e ≤ n)).length ≤
      (ns.flatMap binChain).length
  · exact ⟨_, good_filter ha hmem, hS.trans hlen, h.trans hT⟩
  · exact ⟨_, good_flatMap_binChain hpos, by dsimp only at hlen ⊢; omega, hT⟩

/-- **Completeness.** A well-formed instance passes a list that passes the check apart from the
bound and has at most `K + 1` entries. -/
private theorem check_complete {i : AdditionChainSequenceInstance} {S : Certificate}
    (hw : WellFormed i) (hS : Good i.1 S) (hlen : S.length ≤ i.2 + 1) : check i S = true := by
  simp only [check, isStep, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨hw.1, hw.2.2⟩, fun s hs => (hS.1 s hs).1⟩, hS.2.1⟩, hS.2.2⟩, hlen⟩

/-- Let `N` be the length of the encoding of the targets. A list with at most `N` entries, each at
most some target, has an encoding of at most `N (N + 1)` bits. -/
private theorem length_encode_le {ns : List ℕ} {S : Certificate}
    (hS : ∀ s ∈ S, ∃ n ∈ ns, s ≤ n) (hlen : S.length ≤ (bitEncode ns).length) :
    (bitEncode S).length ≤ (bitEncode ns).length * ((bitEncode ns).length + 1) := by
  have hsize : ∀ s ∈ S, (bitEncode s).length ≤ (bitEncode ns).length / 2 := fun s hs => by
    obtain ⟨n, hn, hsn⟩ := hS s hs
    have h₁ := Nat.size_le_size hsn
    have h₂ := PolyTimeKit.length_bitEncode_le_of_mem hn
    rw [BinaryNatEncoding.length_bitEncode] at h₂ ⊢
    omega
  exact (PolyTimeKit.length_bitEncode_list_le hsize).trans (Nat.mul_le_mul hlen (by omega))

/-- **ADDITION CHAIN FOR A SEQUENCE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem additionChainSequence_mem_NP :
    additionChainSequenceDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ AdditionChainSequenceFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) polyCheck (fun _ _ => check_sound) (Polynomial.X * (Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := AdditionChainSequenceInstance) x <;>
      simp [additionChainSequenceDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨S, hS, hK, hlen⟩ := exists_good hw hf
    refine ⟨S, check_complete hw hS hK,
      (length_encode_le (fun s hs => (hS.1 s hs).2) hlen).trans ?_⟩
    have hi : (bitEncode i.1).length ≤ (bitEncode i).length := by
      rw [PolyTimeKit.length_bitEncode_prod]
      omega
    simpa using Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)

end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence
