/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RCPSPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Resource-constrained project scheduling belongs to NP

The certificate supplies a topological ordering of the jobs and their start times. The total
demand of the active jobs is checked at the start of each job, not at every time unit: any
nonempty set of simultaneously active jobs was already active at its latest start.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate and its check -/

-- An ordering of the jobs, and the start time of each job.
private abbrev Cert := List ℕ × List ℕ

-- The jobs active at time `t` under the start times `s`.
private def active (i : RCPSPInstance) (s : List ℕ) (t : ℕ) : List ℕ :=
  (List.range i.1.length).filter fun j =>
    decide (s.getD j 0 ≤ t) && decide (t < s.getD j 0 + (i.1.getD j (0, 0)).1)

-- The total resource demand of the jobs in `l`.
private def demand (i : RCPSPInstance) (l : List ℕ) : ℕ :=
  (l.map fun j => (i.1.getD j (0, 0)).2).sum

-- The ordering lists every job once and puts the first job of each precedence pair before the
-- second, whose start is no earlier than the end of the first. Every job ends by the deadline, and
-- the jobs active at its start demand at most the capacity.
private def check (i : RCPSPInstance) (c : Cert) : Bool :=
  decide (c.1.length = i.1.length) && decide (c.2.length = i.1.length) &&
    (i.2.1.all fun p => decide (p.1 < i.1.length) && decide (p.2 < i.1.length) &&
      decide (c.1.idxOf p.1 < c.1.idxOf p.2) &&
      decide (c.2.getD p.1 0 + (i.1.getD p.1 0).1 ≤ c.2.getD p.2 0)) &&
    (List.range i.1.length).all fun k => decide (k ∈ c.1) &&
      decide (c.2.getD k 0 + (i.1.getD k (0, 0)).1 ≤ i.2.2.2) &&
      decide (demand i (active i c.2 (c.2.getD k 0)) ≤ i.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : RCPSPInstance × Cert => check z.1 z.2 := by
  unfold check demand active
  fun_prop

/-! ### Soundness -/

-- If the jobs active at each start demand at most the capacity, then so do any distinct jobs that
-- are active at one time `t`: all of them are active at the latest of their starts.
private theorem demand_le {i : RCPSPInstance} {s l : List ℕ} {t : ℕ}
    (hs : ∀ k < i.1.length, demand i (active i s (s.getD k 0)) ≤ i.2.2.1) (hd : l.Nodup)
    (ha : ∀ j ∈ l, j < i.1.length ∧ s.getD j 0 ≤ t ∧ t < s.getD j 0 + (i.1.getD j (0, 0)).1) :
    demand i l ≤ i.2.2.1 := by
  obtain rfl | hl := eq_or_ne l []
  · exact Nat.zero_le _
  obtain ⟨k, hk, hmax⟩ := l.toFinset.exists_max_image (fun j => s.getD j 0) (by simpa using hl)
  obtain ⟨hki, hkt, -⟩ := ha k (List.mem_toFinset.mp hk)
  obtain ⟨m, hm, hsub⟩ := List.subperm_of_subset (l₂ := active i s (s.getD k 0)) hd fun j hj => by
    simpa [active] using ⟨(ha j hj).1, hmax j (by simpa using hj), hkt.trans_lt (ha j hj).2.2⟩
  exact ((hm.map _).sum_eq.symm.trans_le
    ((hsub.map _).sum_le_sum fun _ _ => Nat.zero_le _)).trans (hs k hki)

private theorem sound {i : RCPSPInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ RCPSPFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨ho, hs⟩, he⟩, hk⟩ := h
  have hp : c.1.Perm (List.range i.1.length) :=
    ((List.subperm_of_subset List.nodup_range fun j hj =>
      (hk j (List.mem_range.mp hj)).1.1).perm_of_length_le (by simp [ho])).symm
  exact ⟨fun p h => ⟨(he p h).1.1.1, (he p h).1.1.2, fun e => (he p h).1.2.ne (e ▸ rfl), c.1, hp,
    fun q h => (he q h).1.2⟩, c.2, hs, fun j hj => (hk j hj).1.2, fun p h => (he p h).2,
    fun t _ ⟨l, hd, ha, hl⟩ => hl.not_ge (demand_le (fun k h => (hk k h).2) hd ha)⟩

/-! ### Completeness -/

-- A well-formed feasible instance has an accepted certificate whose encoding has length at most
-- `3 N (2 N + 1) + 1`, where `N` is the length of the encoding of the instance.
private theorem complete {i : RCPSPInstance} (hw : WellFormed i) (hf : RCPSPFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤
      3 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1 := by
  obtain ⟨s, hlen, hd, he, hs⟩ := hf
  obtain ⟨o, ho, before⟩ : ∃ o : List ℕ, o.Perm (List.range i.1.length) ∧
      ∀ p ∈ i.2.1, o.idxOf p.1 < o.idxOf p.2 := by
    by_cases h : ∃ p, p ∈ i.2.1
    · exact (hw _ h.choose_spec).2.2.2
    · exact ⟨_, .refl _, fun p hp => (h ⟨p, hp⟩).elim⟩
  have hol : o.length = i.1.length := by simpa using ho.length_eq
  refine ⟨(o, s), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨hol, hlen⟩, fun p hp => ⟨⟨⟨(hw p hp).1, (hw p hp).2.1⟩, before p hp⟩, he p hp⟩⟩,
      fun k hk => ⟨⟨ho.mem_iff.mpr (List.mem_range.mpr hk), hd k hk⟩, ?_⟩⟩
    by_contra! h
    have ha (j) (hj : j ∈ active i s (s.getD k 0)) : j < i.1.length ∧ s.getD j 0 ≤ s.getD k 0 ∧
        s.getD k 0 < s.getD j 0 + (i.1.getD j (0, 0)).1 := by simpa [active] using hj
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (active i s (s.getD k 0)) fun e =>
      Nat.not_lt_zero _ (e ▸ h)
    exact hs _ ((ha j hj).2.2.trans_le (hd j (ha j hj).1)) ⟨_, List.nodup_range.filter _, ha, h⟩
  · have hn := PolyRaw.length_le_encode_list i.1
    have hi : (bitEncode i).length = 2 * (bitEncode i.1).length + 1 +
        (2 * (bitEncode i.2.1).length + 1 + (2 * i.2.2.1.size + 1 + i.2.2.2.size)) := by
      simp [PolyRaw.encode_prod]
    have h₁ := bounded_nat_list_encode_length_le o (bitEncode i).length (by omega) fun j hj => by
      have := List.mem_range.mp (ho.mem_iff.mp hj)
      omega
    have h₂ : (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
      refine (list_nat_encode_length_le s _ fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have := hd j (hlen ▸ hj)
      rw [List.getD_eq_getElem _ _ hj] at this
      exact (Nat.size_le_size ((Nat.le_add_right _ _).trans this)).trans (by omega)
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    omega

/-- **RESOURCE-CONSTRAINED PROJECT SCHEDULING belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem rcpsp_mem_NP : rcpspDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RCPSPFeasible i)
    (polyCanonical_prod cp (polyCanonical_prod cp (polyCanonical_prod cn cn)))
    (polyDecodable_prod dp (polyDecodable_prod dp (polyDecodable_prod dn dn)))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (3 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1) fun i h => by simpa using complete h.1 h.2
  cases hx : bitDecode (α := RCPSPInstance) x <;> simp [rcpspDec, hx]

end MetaMathlibExt.Complexity.NPComplete.RCPSP
