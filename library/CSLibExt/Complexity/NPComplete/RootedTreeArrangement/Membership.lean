/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RootedTreeArrangementDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.RootedTreeArrangement.PrefixLayout
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ROOTED TREE ARRANGEMENT belongs to NP

For a well-formed instance `(n, E, K)` with `0 < n`, the verifier checks a prefix layout of
cost at most `K`. The certificate `(T, D)` records a word for each endpoint in a table `T` and,
for each edge in order, the suffix in `D` extending the shorter word to the longer one. The
verifier compares letters as bit strings, not as decoded numbers. It allows repeated records,
but two records must have the same vertex exactly when they have the same word.

`rootedTreeArrangement_mem_NP` applies `mem_NP_of_polyRaw` to the test on decoded values.
`Verification.check` runs the same test after splitting the raw certificate into its two fields.
Each yes-instance `x` has an accepted certificate of length at most `100 * (x.length + 1) ^ 3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

private abbrev Bits := List Bool

/-! ### The certificate -/

-- Every payload is a letter, including the empty string and noncanonical encodings of numbers.
private structure Letter where
  bits : Bits
  deriving DecidableEq

private instance instLetterEncoding : BitstringEncoding Letter where
  encode := Letter.bits
  decode x := some ⟨x⟩
  decode_encode _ := rfl

private structure Entry where
  vertex : ℕ
  word : List Letter

-- Keep the two field scans of the bit-string verifier, even on an incomplete first frame.
private instance instEntryEncoding : BitstringEncoding Entry where
  encode p := bitEncode (p.vertex, p.word)
  decode x := (bitDecode (afterFrame x)).map (Entry.mk (decodeNat (firstFrame x)))
  decode_encode p := by
    simp [PolyRaw.encode_pair]

private abbrev Certificate := List Entry × List (List Letter)

private theorem canonicalInstance : PolyCanonical RootedTreeArrangementInstance :=
  polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)

private theorem decodableInstance : PolyDecodable RootedTreeArrangementInstance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)

private theorem canonicalCert : PolyCanonical Certificate := by
  have hL : PolyCanonical Letter :=
    ⟨_, polyId, fun _ _ h => congrArg Letter.bits (Option.some.inj h)⟩
  have hW := polyCanonical_list hL
  have hT : PolyCanonical Entry := by
    obtain ⟨N, hN, hn⟩ := polyCanonical_nat
    obtain ⟨W, hw, he⟩ := hW
    refine ⟨_, polyPack (polyFirstFrame.comp hN) (polyAfterFrame.comp hw), fun x p hp => ?_⟩
    change (bitDecode (afterFrame x)).map (Entry.mk (decodeNat (firstFrame x))) = some p at hp
    obtain ⟨w, h, rfl⟩ := Option.map_eq_some_iff.mp hp
    simp only [Function.comp_apply, hn _ (decodeNat _) rfl, he _ _ h]
    rfl
  exact polyCanonical_prod (polyCanonical_list hT) (polyCanonical_list hW)

private theorem decodableCert : PolyDecodable Certificate := by
  have hL : PolyDecodable Letter := fun _ _ => (PolyRaw.const true).isPolyTime
  have hW := polyDecodable_list hL
  have hT : PolyDecodable Entry := by
    intro g hg
    convert hW _ (hg.comp polyAfterFrame) using 2 with x
    exact Option.isSome_map
  exact polyDecodable_prod (polyDecodable_list hT) (polyDecodable_list hW)

/-! ### The verifier -/

-- Whether the encoded edge list `E` lists the edges of a simple graph on the vertices below `N`,
-- each edge once: the check of GRAPH COLORING with every endpoint as its own color.
public def edgesOk (N E : List Bool) : Bool := gcCheck (delimit N ++ (delimit E ++ N)) E

public theorem edgesOk_iff {N E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) :
    edgesOk N E = true ↔ es.Nodup ∧
      ∀ e ∈ es, e.1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  have hN : bitDecode N = some (decodeNat N) := rfl
  have h : edgesOk N E = GraphColoring.Verification.ok (decodeNat N) (decodeNat N) es es := by
    simp only [edgesOk, gcCheck, bitDecode_prod_of_undelimit (undelimit_delimit _ _),
      Option.bind_some, hN, hE, Option.map_some]
  rw [h]
  exact ⟨fun h => (GraphColoring.Verification.sound h).1,
    fun h => InducedPath.ok_self (K := decodeNat N) h⟩

public theorem polyEdgesOk {N E : List Bool → List Bool} (hN : IsPolyTime N) (hE : IsPolyTime E) :
    IsPolyTime fun s => edgesOk (N s) (E s) :=
  (polyPair (polyPack hN (polyPack hE hN)) hE).comp isPolyTime_gcCheck

private def layoutCheck (E : List (ℕ × ℕ)) (K : ℕ) (c : Certificate) : Bool :=
  let (T, D) := c
  (T.all fun p => T.all fun q => decide (p.vertex = q.vertex) == decide (p.word = q.word)) &&
    decide (E.length = D.length) &&
    ((E.zip D).all fun r => T.any fun p => T.any fun q =>
      decide (r.1.1 = p.vertex) && decide (r.1.2 = q.vertex) &&
      (decide (p.word ++ r.2 = q.word) || decide (q.word ++ r.2 = p.word))) &&
    decide (D.flatten.length ≤ K)

private def verify (z : RootedTreeArrangementInstance × Certificate) : Bool :=
  let (n, E, K) := z.1
  decide (E.dedup = E) && (E.all fun e => decide (e.1 < n) && decide (e.2 < n) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
    (decide (0 < n) && decide (0 < K)) && layoutCheck E K z.2

private theorem verify_iff {n K : ℕ} {E : List (ℕ × ℕ)} {T : List Entry} {D : List (List Letter)} :
    verify ((n, E, K), T, D) = true ↔ WellFormed (n, E, K) ∧ 0 < n ∧
      (∀ p ∈ T, ∀ q ∈ T, (p.vertex = q.vertex ↔ p.word = q.word)) ∧ E.length = D.length ∧
      (∀ r ∈ E.zip D, ∃ p ∈ T, ∃ q ∈ T, r.1.1 = p.vertex ∧ r.1.2 = q.vertex ∧
        (p.word ++ r.2 = q.word ∨ q.word ++ r.2 = p.word)) ∧ D.flatten.length ≤ K := by
  simp only [verify, layoutCheck, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
    List.dedup_eq_self, beq_iff_eq, decide_eq_decide, ne_eq, and_assoc]
  tauto

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyVerify : PolyRaw verify := by
  have hv : PolyRaw Entry.vertex := ⟨_, polyFirstFrame, fun p => firstFrame_delimit _ _⟩
  have hw : PolyRaw Entry.word := ⟨_, polyAfterFrame, fun p => afterFrame_delimit _ _⟩
  unfold verify layoutCheck
  simp only [beq_eq_decide]
  fun_prop

private def certCheck (E K T D : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) E).elim false fun es =>
    (bitDecode (delimit T ++ D)).elim false (layoutCheck es (decodeNat K))

-- Whether the certificate `w` shows that `x` encodes a yes-instance.
public def Verification.check (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  (bitDecode (α := RootedTreeArrangementInstance) x).isSome && edgesOk N E &&
    (!N.isEmpty && !K.isEmpty) && certCheck E K (firstFrame w) (afterFrame w)

-- Repack the two fields exactly as read by the public verifier.
private theorem check_eq (x w : Bits) : Verification.check x w =
    (bitDecode (delimit x ++ (delimit (firstFrame w) ++ afterFrame w))).elim false verify := by
  rw [bitDecode_prod_of_undelimit (undelimit_delimit _ _)]
  cases hx : bitDecode (α := RootedTreeArrangementInstance) x with
  | none => simp [Verification.check, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields hr
    have hpos (p : Bits) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
      rw [Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
      simp
    rw [Bool.eq_iff_iff]
    cases hc : bitDecode (α := Certificate) (delimit (firstFrame w) ++ afterFrame w) <;>
      simp only [Verification.check, certCheck, hx, Option.isSome_some, he, hc,
        Option.bind_some, Option.map_some, Option.map_none, Option.elim_some, Option.elim_none,
        Bool.true_and, Bool.and_eq_true, edgesOk_iff he, hpos, Option.some.inj hn,
        Option.some.inj hk, verify, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.dedup_eq_self, ne_eq, and_assoc, Bool.and_false]

public theorem Verification.isPolyTime_check :
    IsPolyTime fun q : List Bool × List Bool => Verification.check q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hw := polyAfterFrame.comp hu
  have hp := polyPack (polyFirstFrame.comp hu) (polyPack (hw.comp polyFirstFrame)
    (hw.comp polyAfterFrame))
  have hv := PolyRaw.decodeElim (polyCanonical_prod canonicalInstance canonicalCert)
    (polyDecodable_prod decodableInstance decodableCert) polyVerify false
  refine polyEncoded (polyBit (hp.comp hv)) ?_
  intro q
  simp only [Function.comp_apply, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, check_eq, PolyRaw.encode_bool]

/-! ### Soundness and completeness -/

private theorem sound (i : RootedTreeArrangementInstance) (c : Certificate)
    (h : verify (i, c) = true) : WellFormed i ∧ RootedTreeArrangementFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨T, D⟩ := c
  obtain ⟨hw, hn, agree, len, joins, cost⟩ := verify_iff.mp h
  have hW (v : ℕ) : ∃ L, ∀ p ∈ T, p.vertex = v → p.word = L := by
    by_cases hv : ∃ p ∈ T, p.vertex = v
    · obtain ⟨p, hp, rfl⟩ := hv
      exact ⟨p.word, fun q hq he => (agree q hq p hp).mp he⟩
    · exact ⟨[], fun p hp he => absurd ⟨p, hp, he⟩ hv⟩
  choose W hW using hW
  have key : ∀ r ∈ E.zip D, (∃ p ∈ T, p.vertex = r.1.1) ∧ (∃ q ∈ T, q.vertex = r.1.2) ∧
      (W r.1.1 <+: W r.1.2 ∨ W r.1.2 <+: W r.1.1) ∧
      Nat.dist (W r.1.1).length (W r.1.2).length = r.2.length := by
    intro r hr
    obtain ⟨p, hp, q, hq, h₁, h₂, h₃⟩ := joins r hr
    refine ⟨⟨p, hp, h₁.symm⟩, ⟨q, hq, h₂.symm⟩, ?_⟩
    rw [hW _ p hp h₁.symm, hW _ q hq h₂.symm] at h₃
    rcases h₃ with h₃ | h₃
    · exact ⟨Or.inl ⟨_, h₃⟩, by simp [← h₃, Nat.dist]⟩
    · exact ⟨Or.inr ⟨_, h₃⟩, by simp [← h₃, Nat.dist]⟩
  have hfst : (E.zip D).map Prod.fst = E := List.map_fst_zip len.le
  have hsnd : (E.zip D).map Prod.snd = D := List.map_snd_zip len.ge
  have hzip (e : ℕ × ℕ) (he : e ∈ E) : ∃ r ∈ E.zip D, r.1 = e := by
    rw [← hfst] at he
    exact List.mem_map.mp he
  have hrec (v : ℕ) (hv : v ∈ endpoints E) : ∃ p ∈ T, p.vertex = v := by
    obtain ⟨e, he, rfl | rfl⟩ := exists_mem_of_mem_endpoints hv <;> obtain ⟨r, hr, rfl⟩ := hzip e he
    exacts [(key r hr).1, (key r hr).2.1]
  refine ⟨hw, feasible_of_prefixLayout hw hn (W := W) ⟨?_, ?_, ?_⟩⟩
  · intro u hu v hv huv
    obtain ⟨p, hp, hp'⟩ := hrec u hu
    obtain ⟨q, hq, hq'⟩ := hrec v hv
    rw [← hp', ← hq']
    exact (agree p hp q hq).mpr (by rw [hW u p hp hp', hW v q hq hq', huv])
  · intro e he
    obtain ⟨r, hr, rfl⟩ := hzip e he
    exact (key r hr).2.2.1
  · refine le_of_eq_of_le ?_ cost
    rw [List.length_flatten]
    conv_lhs => rw [← hfst]
    conv_rhs => rw [← hsnd]
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun r hr => (key r hr).2.2.2)

private def rest (a b : List Letter) : List Letter :=
  if a <+: b then b.drop a.length else a.drop b.length

private theorem rest_spec {a b : List Letter} (h : a <+: b ∨ b <+: a) :
    (a ++ rest a b = b ∨ b ++ rest a b = a) ∧ (rest a b).length = Nat.dist a.length b.length := by
  unfold rest
  split
  · rename_i hab
    obtain ⟨t, rfl⟩ := hab
    simp [Nat.dist]
  · rename_i hab
    obtain ⟨t, rfl⟩ := h.resolve_left hab
    simp [Nat.dist]

private def certificate (E : List (ℕ × ℕ)) (W : ℕ → List Letter) : Certificate :=
  ((endpoints E).map fun v => ⟨v, W v⟩, E.map fun e => rest (W e.1) (W e.2))

private theorem length_certificate {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {W : ℕ → List Letter}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hW : ∀ v, (W v).length ≤ 2 * E.length ∧ ∀ a ∈ W v, a.bits.length ≤ n.size) :
    (bitEncode (certificate E W)).length ≤ 100 * (x.length + 1) ^ 3 := by
  have he : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
    simp only [List.length_append, length_delimit]
    omega
  have word {l : List Letter} {v : ℕ} (h : l.Sublist (W v)) :
      (bitEncode l).length ≤ 4 * (x.length + 1) ^ 2 := by
    have hb := PolyRaw.length_encode_list_le l (x.length + 1) fun a ha =>
      ((hW v).2 a (h.subset ha)).trans hn
    have hl := h.length_le.trans ((hW v).1.trans (Nat.mul_le_mul_left 2 he))
    nlinarith
  have h₁ := PolyRaw.length_encode_list_le (certificate E W).1 (7 * (x.length + 1) ^ 2) (by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hv := endpoints_lt (fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩) hv
    have := (Nat.size_le_size hv.le).trans hn
    have := word (List.Sublist.refl (W v))
    change (delimit (bitEncode v) ++ bitEncode (W v)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith)
  have h₂ := PolyRaw.length_encode_list_le (certificate E W).2 (4 * (x.length + 1) ^ 2) (by
    intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    unfold rest
    split <;> exact word (List.drop_sublist _ _))
  have hl : (endpoints E).length = 2 * E.length := by simp [endpoints, two_mul]
  simp only [certificate, List.length_map, hl] at h₁ h₂
  have h₁ := h₁.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he))
  have h₂ := h₂.trans (Nat.mul_le_mul_right _ he)
  rw [PolyRaw.length_encode_prod]
  dsimp only [certificate]
  ring_nf at h₁ h₂ ⊢
  omega

private theorem complete {x : Bits} {i : RootedTreeArrangementInstance} (hx : bitDecode x = some i)
    (h : WellFormed i ∧ RootedTreeArrangementFeasible i) :
    ∃ c, verify (i, c) = true ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, U, hu, hb⟩ := exists_prefixLayout h.1 h.2
  let letter := fun a : ℕ => Letter.mk (bitEncode a)
  let W := fun v => (U v).map letter
  have hi : Function.Injective letter := by
    intro a b hab
    simpa [letter] using congrArg (decodeNat ∘ Letter.bits) hab
  have hc (e : ℕ × ℕ) (he : e ∈ E) : W e.1 <+: W e.2 ∨ W e.2 <+: W e.1 :=
    (hu.comparable e he).imp (·.map _) (·.map _)
  refine ⟨certificate E W, verify_iff.mpr ⟨h.1, hn, ?_, (List.length_map _).symm, ?_, ?_⟩,
    length_certificate hx h.1 ?_⟩
  · intro p hp q hq
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hq
    exact ⟨congrArg W, fun he => hu.injOn hu' hv' (List.map_injective_iff.mpr hi he)⟩
  · intro r hr
    rw [List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self] at hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂⟩ := mem_endpoints he
    exact ⟨_, List.mem_map_of_mem h₁, _, List.mem_map_of_mem h₂, rfl, rfl, (rest_spec (hc e he)).1⟩
  · rw [List.length_flatten, List.map_map]
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun e he => ?_)) hu.cost
    simpa only [W, List.length_map, Function.comp_apply] using (rest_spec (hc e he)).2
  · intro v
    refine ⟨by simpa [W] using (hb v).1, fun a ha => ?_⟩
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
    simpa [letter] using Nat.size_le_size ((hb v).2 b hb').le

public theorem Verification.dec_iff_check (x : List Bool) : rootedTreeArrangementDec x = true ↔
    ∃ w : List Bool, w.length ≤ 100 * (x.length + 1) ^ 3 ∧ Verification.check x w = true := by
  cases hx : bitDecode (α := RootedTreeArrangementInstance) x with
  | none => simp [rootedTreeArrangementDec, hx, Verification.check]
  | some i =>
    simp only [rootedTreeArrangementDec, hx, decide_eq_true_eq, check_eq,
      bitDecode_prod_of_undelimit (undelimit_delimit x _), Option.bind_some]
    constructor
    · intro h
      obtain ⟨c, hc, hl⟩ := complete hx h
      refine ⟨bitEncode c, hl, ?_⟩
      simp only [PolyRaw.encode_prod c, firstFrame_delimit, afterFrame_delimit]
      rw [← PolyRaw.encode_prod c, bitDecode_bitEncode, Option.map_some, Option.elim_some, hc]
    · rintro ⟨w, -, h⟩
      cases hc : bitDecode (α := Certificate) (delimit (firstFrame w) ++ afterFrame w) with
      | none => simp [hc] at h
      | some c => exact sound i c (by simpa [hc] using h)

/-- **ROOTED TREE ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem rootedTreeArrangement_mem_NP :
    rootedTreeArrangementDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RootedTreeArrangementFeasible i)
    canonicalInstance decodableInstance canonicalCert decodableCert ?_ polyVerify sound
    (Polynomial.C 100 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := RootedTreeArrangementInstance) x <;>
      simp [rootedTreeArrangementDec, hx]
  · intro i hi
    simpa using complete (bitDecode_bitEncode i) hi

end MetaMathlibExt.Complexity.NPComplete.RootedTreeArrangement
