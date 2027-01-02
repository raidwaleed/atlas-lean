/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinFeaturesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MIN-FEATURES belongs to NP

A certificate for an instance `(f, X, n)` is a list `L` of input features. The check
`check i L` asks that the instance is well formed, that `n ≤ f`, that `L` has at most `n`
entries, each below `f`, and that any two examples of `X` that agree on every feature of `L` have
the same target value. `L` may list fewer than `n` features, so that an instance with no examples,
whose numbers `f` and `n` need not be small, passes the empty certificate when `n ≤ f`.

* `check_sound`: a passing certificate gives a well-formed instance with a sufficient set of
  exactly `n` features, the features of `L` enlarged inside `{0, …, f - 1}`.
* `check_complete`: a well-formed instance with a sufficient set of exactly `n` features passes
  the list of the features of that set, or the empty list when there are no examples. That
  certificate has at most `N (2 N + 1)` bits, where `N` is the encoded length of the instance:
  with an example, `n ≤ f ≤ N`, since every example has `f` feature values.
* `minFeatures_mem_NP`: MIN-FEATURES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinFeatures

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a certificate `L` against a decoded instance `(f, X, n)`. A feature value missing
from an example's vector counts as false. -/
private def check (i : MinFeaturesInstance) (L : List ℕ) : Bool :=
  i.2.1.all (fun x => decide (x.1.length = i.1)) && !decide (i.1 < i.2.2) &&
    !decide (i.2.2 < L.length) && L.all (fun j => decide (j < i.1)) &&
    i.2.1.all fun x => i.2.1.all fun y =>
      !(L.all fun j => decide (x.1.getD j false = y.1.getD j false)) || decide (x.2 = y.2)

private theorem check_iff {i : MinFeaturesInstance} {L : List ℕ} :
    check i L = true ↔ WellFormed i ∧ i.2.2 ≤ i.1 ∧ L.length ≤ i.2.2 ∧ (∀ j ∈ L, j < i.1) ∧
      ∀ x ∈ i.2.1, ∀ y ∈ i.2.1,
        (∀ j ∈ L, x.1.getD j false = y.1.getD j false) → x.2 = y.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, decide_eq_true_eq, not_lt, imp_iff_not_or, and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance with a sufficient set of
exactly `n` features. -/
private theorem check_sound {i : MinFeaturesInstance} {L : List ℕ} (h : check i L = true) :
    WellFormed i ∧ MinFeaturesFeasible i := by
  obtain ⟨hw, hnf, hLn, hLf, hX⟩ := check_iff.mp h
  -- The features of `L`, enlarged to exactly `n` features.
  obtain ⟨S, hLS, hS⟩ := Finset.exists_superset_card_eq
    (s := L.toFinset.attachFin fun j hj => hLf j (List.mem_toFinset.mp hj))
    ((Finset.card_attachFin _ _).trans_le ((List.toFinset_card_le L).trans hLn))
    (by simpa using hnf)
  exact ⟨hw, S, hS, fun x hx y hy hxy => hX x hx y hy fun j hj =>
    hxy ⟨j, hLf j hj⟩ (hLS (by simpa using hj))⟩

/-- **Completeness.** A well-formed instance with a sufficient set of exactly `n` features has a
passing certificate of at most `N (2 N + 1)` bits, where `N` is the encoded length of the
instance. -/
private theorem check_complete {i : MinFeaturesInstance} (hw : WellFormed i)
    (h : MinFeaturesFeasible i) : ∃ L, check i L = true ∧
      (bitEncode L).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨f, X, n⟩ := i
  obtain ⟨S, hS, hsuff⟩ := h
  have hnf : S.card ≤ f := card_finset_fin_le S
  cases X with
  | nil => exact ⟨[], check_iff.mpr ⟨hw, hS ▸ hnf, by simp⟩, Nat.zero_le _⟩
  | cons e X =>
    refine ⟨S.toList.map Fin.val, check_iff.mpr ⟨hw, hS ▸ hnf, by simp [hS], by simp,
      fun x hx y hy hxy => hsuff x hx y hy fun k hk =>
        hxy k (List.mem_map_of_mem (Finset.mem_toList.mpr hk))⟩, ?_⟩
    have hf : f ≤ (bitEncode ((f, e :: X, n) : MinFeaturesInstance)).length := by
      have he : e.1.length = f := hw e (by simp)
      have := PolyRaw.length_le_encode_list e.1
      simp only [PolyRaw.encode_prod, PolyRaw.encode_cons, List.length_append, length_delimit]
      omega
    exact (bounded_nat_list_encode_length_le _ f (by simpa using hnf) (by simp)).trans
      (Nat.mul_le_mul hf (by omega))

/-- **MIN-FEATURES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minFeatures_mem_NP :
    minFeaturesDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinFeaturesFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod (polyCanonical_list polyCanonical_bool) polyCanonical_bool)) hn))
    (polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_bool)) hn'))
    (polyCanonical_list hn) (polyDecodable_list hn') (fun x => ?_) ?_ (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1))
    fun i h => by simpa using check_complete h.1 h.2
  · cases hx : bitDecode (α := MinFeaturesInstance) x <;> simp [minFeaturesDec, hx]
  · unfold check
    fun_prop

end MetaMathlibExt.Complexity.NPComplete.MinFeatures
