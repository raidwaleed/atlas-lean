/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SiphonPrimeDecomposition
import Mathlib.RingTheory.Ideal.Operations

/-!
# Minimal siphons and the binomial ideal $J_G$

For a weakly reversible chemical reaction network $N$ on finitely many species $S$, the minimal
siphons of $N$ are precisely the inclusion-minimal variable sets $\{i \in S : c_i \in P\}$ among
minimal primes $P$ of $J_G + \langle \prod_{s \in S} c_s \rangle$ in $\mathbb{Q}[c_s : s \in S]$,
where $J_G = \langle c^{\mathrm{prod}\,r} - c^{\mathrm{src}\,r} \rangle$ is the reaction binomial
ideal.

## Proof overview

1. Every prime $P \supseteq J_G + \langle \prod_s c_s \rangle$ has nonempty variable set
   $\mathrm{varSet}(P)$ closed backward under reactions, because $c^{\mathrm{prod}\,r} \in P$ and
   $c^{\mathrm{prod}\,r} - c^{\mathrm{src}\,r} \in P$ force $c^{\mathrm{src}\,r} \in P$.
2. Conversely, for any siphon $U$ of a weakly reversible network $N$, the evaluation homomorphism
   $\varphi_U : \mathbb{Q}[c_s : s \in S] \to \mathbb{Q}$ sending $c_s \mapsto 0$ for $s \in U$
   and $c_s \mapsto 1$ for $s \notin U$ has prime kernel containing $J_G + \langle \prod_s c_s
   \rangle$ and variable set exactly $U$: weak reversibility propagates meeting $U$ from
   $\mathrm{src}\,r$ back to $\mathrm{prod}\,r$, so every binomial evaluates to $0 - 0$ or
   $1 - 1$. Passing to a minimal prime $Q \le \ker \varphi_U$ yields $\mathrm{varSet}(Q)
   \subseteq U$.

## References

* Anne Shiu and Bernd Sturmfels, *Siphons in Chemical Reaction Networks*, Bulletin of
  Mathematical Biology 72 (2010), 1448–1463, arXiv:0904.4529, Theorem 3.1 (second clause).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

private lemma mem_varSet' {S : Type*} [Fintype S]
    {P : Ideal (MvPolynomial S ℚ)} {i : S} :
    i ∈ varSet P ↔ X i ∈ P := by
  simp [varSet]

private lemma mono_mem_iff' {S : Type*} [Fintype S]
    {P : Ideal (MvPolynomial S ℚ)} [hP : P.IsPrime] {y : S → ℕ} :
    mono y ∈ P ↔ ∃ i ∈ varSet P, 0 < y i := by
  rw [mono, Ideal.IsPrime.prod_mem_iff]
  simp only [Finset.mem_univ, true_and, mem_varSet']
  constructor
  · rintro ⟨i, hi⟩
    have hpos : 0 < y i :=
      Nat.pos_of_ne_zero fun he => hP.one_notMem (by simpa [he] using hi)
    exact ⟨i, (hP.pow_mem_iff_mem (y i) hpos).mp hi, hpos⟩
  · rintro ⟨i, hi, hpos⟩
    exact ⟨i, (hP.pow_mem_iff_mem (y i) hpos).mpr hi⟩

private lemma isSiphon_varSet_of_idealJ_sup_prodIdeal_le {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (P : Ideal (MvPolynomial S ℚ)) [hP : P.IsPrime]
    (hle : idealJ N ⊔ prodIdeal ≤ P) :
    IsSiphon N (varSet P) := by
  rw [sup_le_iff] at hle
  obtain ⟨hJ, hprod⟩ := hle
  rw [isSiphon_iff_reaction_closed]
  constructor
  · rw [prodIdeal, Ideal.span_singleton_le_iff_mem, Ideal.IsPrime.prod_mem_iff] at hprod
    obtain ⟨i, _, hi⟩ := hprod
    exact ⟨i, mem_varSet'.mpr hi⟩
  · intro r hpr
    have hprod_mem : mono (N.prod r) ∈ P := (mono_mem_iff' (P := P)).mpr hpr
    have hdiff_mem : mono (N.prod r) - mono (N.src r) ∈ P :=
      hJ (Ideal.subset_span ⟨r, rfl⟩)
    have hsrc_mem : mono (N.src r) ∈ P := by
      have hsub := P.sub_mem hprod_mem hdiff_mem
      simpa using hsub
    exact (mono_mem_iff' (P := P)).mp hsrc_mem

private noncomputable def siphonEval {S : Type*} (U : Finset S) :
    MvPolynomial S ℚ →+* ℚ :=
  letI := Classical.decEq S
  MvPolynomial.eval fun s => if s ∈ U then (0 : ℚ) else 1

private lemma siphonEval_X {S : Type*} (U : Finset S) (s : S) :
    letI := Classical.decEq S
    siphonEval U (X s) = if s ∈ U then (0 : ℚ) else 1 := by
  classical
  simp [siphonEval]

private lemma siphonEval_mono {S : Type*} [Fintype S] (U : Finset S) (y : S → ℕ) :
    siphonEval U (mono y) = if ∃ i ∈ U, 0 < y i then (0 : ℚ) else 1 := by
  classical
  rw [mono, map_prod]
  simp only [map_pow, siphonEval_X]
  by_cases h : ∃ i ∈ U, 0 < y i
  · rw [ite_eq_left h]
    obtain ⟨i, hiU, hyi⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_left hiU, zero_pow (Nat.ne_of_gt hyi)]
  · rw [ite_eq_right h]
    push Not at h
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hiU : i ∈ U
    · have hyi : y i = 0 := Nat.eq_zero_of_le_zero (h i hiU)
      rw [ite_eq_left hiU, hyi, pow_zero]
    · rw [ite_eq_right hiU, one_pow]

private lemma idealJ_sup_prodIdeal_le_ker_siphonEval {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible) {U : Finset S}
    (hU : IsSiphon N U) :
    idealJ N ⊔ prodIdeal ≤ RingHom.ker (siphonEval U) := by
  rw [sup_le_iff]
  obtain ⟨hne, hclosed⟩ := isSiphon_iff_reaction_closed.mp hU
  constructor
  · rw [idealJ, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, siphonEval_mono, siphonEval_mono]
    have hiff : (∃ i ∈ U, 0 < N.prod r i) ↔ (∃ i ∈ U, 0 < N.src r i) :=
      ⟨hclosed r, N.prop_of_reaches (p := fun c => ∃ i ∈ U, 0 < c i) (hwr r) hclosed⟩
    by_cases h : ∃ i ∈ U, 0 < N.src r i
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, sub_self]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, sub_self]
  · rw [prodIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_prod]
    obtain ⟨u, hu⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    classical
    simp [siphonEval_X, hu]

private lemma varSet_ker_siphonEval {S : Type*} [Fintype S] (U : Finset S) :
    varSet (RingHom.ker (siphonEval U)) = U := by
  classical
  ext i
  rw [mem_varSet', RingHom.mem_ker, siphonEval_X]
  by_cases hi : i ∈ U <;> simp [hi]

/-- **Minimal siphons from `J_G`**: for a weakly reversible network on finitely many species,
each of which occurs with positive coefficient in some source or product complex, a finite set
`Z` of species is a minimal siphon iff it is inclusion-minimal among the sets `{i : c_i ∈ P}` for
`P` a minimal prime of `J_G + ⟨c_1 ⋯ c_s⟩` in the rational polynomial ring. Here `J_G` is the
ideal of the reaction binomials, and siphons are nonempty by definition.

Source: A. Shiu and B. Sturmfels, "Siphons in chemical reaction networks", Bulletin of
Mathematical Biology 72 (2010), 1448–1463, arXiv:0904.4529, Theorem 3.1, second clause. -/
public theorem isMinimalSiphon_iff_idealJ {S ρ : Type*} [Fintype S]
    (N : ReactionNetwork S ρ) (hocc : AllSpeciesOccur N)
    (hwr : N.IsWeaklyReversible) (Z : Finset S) :
    IsMinimalSiphon N Z ↔ IsMinimalVarSet (idealJ N) Z := by
  let _ := hocc
  let I := idealJ N ⊔ prodIdeal
  rw [show IsMinimalSiphon N Z ↔ Minimal (IsSiphon N) Z by
    simp only [IsMinimalSiphon, minimal_iff, eq_comm (a := Z)]]
  rw [show IsMinimalVarSet (idealJ N) Z ↔
    Minimal (fun U => ∃ P ∈ I.minimalPrimes, varSet P = U) Z by
    constructor
    · rintro ⟨hZ, hmin⟩
      refine ⟨hZ, ?_⟩
      rintro _ ⟨P, hP, rfl⟩ hle
      exact (hmin P hP hle).ge
    · intro hZ
      exact ⟨hZ.prop, fun P hP hle => hZ.eq_of_le ⟨P, hP, rfl⟩ hle⟩]
  apply minimal_iff_minimal_of_imp_of_forall
  · rintro _ ⟨P, hP, rfl⟩
    have := hP.isPrime
    exact isSiphon_varSet_of_idealJ_sup_prodIdeal_le N P hP.le
  · intro U hU
    let P : Ideal (MvPolynomial S ℚ) := RingHom.ker (siphonEval U)
    have : P.IsPrime := RingHom.ker_isPrime (siphonEval U)
    have hset : varSet P = U := varSet_ker_siphonEval U
    have hIP : I ≤ P := idealJ_sup_prodIdeal_le_ker_siphonEval N hwr hU
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hIP
    refine ⟨varSet Q, ?_, Q, hQ, rfl⟩
    rw [← hset]
    exact fun i hi => mem_varSet'.mpr (hQP (mem_varSet'.mp hi))

end WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
