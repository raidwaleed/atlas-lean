/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasAcceptedWords
public import MathlibExt.Combinatorics.Words.DumontThomasLeftNumeration
public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
public import MathlibExt.Combinatorics.Words.DumontThomasRepresentationOrder
public import MathlibExt.Combinatorics.Words.DumontThomasProperPrefix
public import MathlibExt.Combinatorics.Words.DumontThomasRepresentationRange
public import MathlibExt.Combinatorics.Words.DumontThomasRightNumeration
public import MathlibExt.Combinatorics.Words.DumontThomasSeedAutomatic
public import MathlibExt.Combinatorics.Words.DumontThomasNumerationDumontThomasRepFibonacciIffFibonacciComplement
public import MathlibExt.Combinatorics.Words.DumontThomasNumerationDumontThomasRepIffStrictMonoRange

import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset

/-!
# Quotient and remainder for negative Dumont–Thomas representations

This module proves `MetaMathlibExt.dumontThomasRep_quotient_remainder_neg` (Lemma 4.9, negative
case, from Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112), mirroring `MetaMathlibExt.dumontThomasRep_quotient_remainder_pos` in
`MathlibExt.Combinatorics.Words.DumontThomasNumeration`.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem length_flatten_map_reverse_range {A : Type*} (n : ℕ) (v : ℕ → List A) :
    ((List.range n).reverse.map v).flatten.length = ∑ j ∈ Finset.range n, (v j).length := by
  rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse_nat,
    ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

private theorem morphIterate_flatten {A : Type*} (η : A → List A) (n : ℕ) (ws : List (List A)) :
    morphIterate η n ws.flatten = (ws.map (morphIterate η n)).flatten := by
  induction ws with
  | nil =>
    simp only [List.flatten_nil, List.map_nil]
    induction n with
    | zero => rfl
    | succ n ih => simpa only [morphIterate_succ_right, morphExtend_nil] using ih
  | cons w ws ih => simp [morphIterate_append, ih]

private theorem expansion_split {A : Type*} (η : A → List A) {b p : ℕ} (hpb : p ≤ b)
    (t : ℕ → List A × A) :
    ((List.range b).reverse.map fun j => morphIterate η j (t j).1).flatten =
      morphIterate η (b - p)
        (((List.range p).map fun i => morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten) ++
      ((List.range (b - p)).reverse.map fun j => morphIterate η j (t j).1).flatten := by
  have hrange : List.range b = List.range (b - p) ++ (List.range p).map (· + (b - p)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpb]
    rw [List.range_add]
    congr 1
    apply List.map_congr_left
    intro i _
    omega
  rw [hrange, List.reverse_append, List.map_append, List.flatten_append]
  congr 1
  rw [morphIterate_flatten, List.map_map, List.map_reverse, List.map_map]
  have hrev : (List.range p).reverse = (List.range p).map (fun i => p - 1 - i) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
  rw [← List.map_reverse, hrev, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' : i < p := List.mem_range.mp hi
  simp only [Function.comp_apply, ← morphIterate_add, show p - 1 - i + (b - p) = b - 1 - i by omega]

/-- **Quotient and remainder for negative positions.** Let $\eta$ be a substitution on an
alphabet $A$ and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$ with least
period $p$ whose seed letters $u_{-1}$ and $u_0$ are both growing. Let $N \ge 2$ and $k$ be
natural numbers with $p \mid k$ and $N \le |\eta^k(u_{-1})|$, and let
$(m_i, a_i)_{0 \le i \le k-1}$ be a $u_{-1}$-admissible sequence with
$\eta^{p-1}(m_{k-1}) \cdots \eta^0(m_{k-p})\, a_{k-p} \ne \eta^p(u_{-1})$ and
$u_{-|\eta^k(u_{-1})|} \cdots u_{-N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$. Let
$q = |\eta^{k-p-1}(m_{k-1}) \cdots \eta^0(m_p)| - |\eta^{k-p}(u_{-1})| \in \mathbb{Z}$ and
$r = |\eta^{p-1}(m_{p-1}) \cdots \eta^0(m_0)|$. Then $r < |\eta^p(u_q)|$ and the letter of
$\eta^p(u_q)$ at position $r$, counting from $0$, is $u_{-N}$; the word
$1\, |m_{k-1}| \cdots |m_p|$ is the Dumont–Thomas complement representation of $q$ for $\eta$,
$u$ and $p$; and $(m_i, a_i)_{0 \le i \le p-1}$ is $u_q$-admissible.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 4.9 (with the `u`-quotient and `u`-remainder of
Section 4). -/
public theorem dumontThomasRep_quotient_remainder_neg {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N k : ℕ)
    (s : ℕ → List A × A) (hN : 2 ≤ N) (hk : p ∣ k)
    (hNk : N ≤ (morphIterate η k [u (-1)]).length)
    (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (htop : ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
      [(s (k - p)).2] ≠ morphIterate η p [u (-1)])
    (hpre : (List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) =
      ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) :
    (morphIterate η p [u ((∑ j ∈ Finset.range (k - p),
        (morphIterate η j (s (j + p)).1).length : ℕ) -
        ((morphIterate η (k - p) [u (-1)]).length : ℤ))])[
        ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length]? = some (u (-N)) ∧
      IsDumontThomasRep η u p
        ((∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ) -
          ((morphIterate η (k - p) [u (-1)]).length : ℤ))
        (1 :: (List.range (k - p)).reverse.map fun j => (s (j + p)).1.length) ∧
      IsLetterAdmissibleSequence η
        (u ((∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ) -
          ((morphIterate η (k - p) [u (-1)]).length : ℤ))) s (p - 1) := by
  let t := fun j => s (j + p)
  let b := k - p
  let qNat := ∑ j ∈ Finset.range b, (morphIterate η j (t j).1).length
  let q : ℤ := (qNat : ℤ) - ((morphIterate η b [u (-1)]).length : ℤ)
  let r := ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length
  change (morphIterate η p [u q])[r]? = some (u (-N)) ∧
    IsDumontThomasRep η u p q (1 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
    IsLetterAdmissibleSequence η (u q) s (p - 1)
  have hper := hu.isTwoSidedPeriodicPoint
  have hp : 0 < p := hper.one_le
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk0
    simp [morphIterate_zero] at hNk
    omega
  have hpk : p ≤ k := Nat.le_of_dvd hkpos hk
  have terminal {w v : List A} {a : A} (h : w ++ [a] <+: v) : v[w.length]? = some a := by
    obtain ⟨more, rfl⟩ := h
    rw [List.getElem?_append_left (by simp), List.getElem?_concat_length]
  have seed_image_eq (n : ℕ) (hd : p ∣ n) :
      morphIterate η n [u (-1)] =
        (List.range (morphIterate η n [u (-1)]).length).map
          (fun i : ℕ => u ((i : ℤ) - (morphIterate η n [u (-1)]).length)) := by
    conv_lhs => rw [hper.iterate_left_seed n hd]
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_map, List.length_reverse, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      congr 1
      omega
  have seed_prefix (n : ℕ) (hd : p ∣ n) (hn : 0 < n) (v : ℕ → List A × A)
      (hv : IsLetterAdmissibleSequence η (u (-1)) v (n - 1)) :
      ((List.range n).reverse.map fun j => morphIterate η j (v j).1).flatten ++ [(v 0).2] <+:
        (List.range (morphIterate η n [u (-1)]).length).map
          (fun i : ℕ => u ((i : ℤ) - (morphIterate η n [u (-1)]).length)) := by
    rw [← seed_image_eq n hd]
    simpa only [Nat.sub_add_cancel hn] using
      IsLetterAdmissibleSequence.expansion_prefix η v (n - 1) (u (-1)) hv
  have seed_terminal {w : List A} {L : ℕ} {a : A}
      (h : w ++ [a] <+: (List.range L).map (fun i : ℕ => u ((i : ℤ) - L))) :
      u ((w.length : ℤ) - L) = a := by
    have hi : w.length < L := Nat.lt_of_succ_le (by simpa using h.length_le)
    simpa only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq]
      using terminal h
  have hNletter : (s 0).2 = u (-N) := by
    have h := seed_prefix k hk hkpos s hs
    rw [← hpre] at h
    have hterm := seed_terminal h
    simp only [List.length_map, List.length_range] at hterm
    rw [show (((morphIterate η k [u (-1)]).length - N : ℕ) : ℤ) -
        ((morphIterate η k [u (-1)]).length : ℤ) = -(N : ℤ) by omega] at hterm
    exact hterm.symm
  have htrunc :
      IsDumontThomasRep η u p q (1 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
        IsLetterAdmissibleSequence η (u q) s (p - 1) := by
    by_cases heq : k = p
    · have hb : b = 0 := Nat.sub_eq_zero_of_le heq.le
      have hq : q = -1 := by simp [q, qNat, hb, morphIterate_zero]
      refine ⟨?_, ?_⟩
      · simpa only [hq, hb, List.range_zero, List.reverse_nil, List.map_nil] using
          isDumontThomasRep_neg_one η u p
      · simpa only [hq, heq] using hs
    have hb : 0 < b := Nat.sub_pos_of_lt (lt_of_le_of_ne hpk (Ne.symm heq))
    have hd : p ∣ b := Nat.dvd_sub hk (dvd_refl p)
    have hpb : p ≤ b := Nat.le_of_dvd hb hd
    have ht : IsLetterAdmissibleSequence η (u (-1)) t (b - 1) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa only [t, Nat.add_right_comm i p 1] using hs.1 (i + p) (by dsimp [b] at hi; omega)
      · simpa only [t, show b - 1 + p = k - 1 by dsimp [b]; omega] using hs.2
    let w := ((List.range b).reverse.map fun j => morphIterate η j (t j).1).flatten
    have hw : w.length = qNat := length_flatten_map_reverse_range b _
    have hqpre := seed_prefix b hd hb t ht
    change w ++ [(t 0).2] <+: _ at hqpre
    have hlet : (s p).2 = u q := by
      simpa only [hw, t, Nat.zero_add, q] using (seed_terminal hqpre).symm
    have htop' :
        ((List.range p).map fun i => morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten ++
          [(t (b - p)).2] ≠ morphIterate η p [u (-1)] := by
      have h1 : ((List.range p).map fun i =>
          morphIterate η (p - 1 - i) (t (b - 1 - i)).1) =
          ((List.range p).map fun i => morphIterate η (p - 1 - i) (s (k - 1 - i)).1) := by
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        simp only [t, show b - 1 - i + p = k - 1 - i by dsimp [b] at hpb ⊢; omega]
      have h2 : t (b - p) = s (k - p) := by
        simp only [t, show b - p + p = k - p by dsimp [b] at hpb ⊢; omega]
      rw [h1, h2]
      exact htop
    have hbound : w.length + 2 ≤ (morphIterate η b [u (-1)]).length := by
      let tTop := fun j => t (j + (b - p))
      have htTop : IsLetterAdmissibleSequence η (u (-1)) tTop (p - 1) := by
        refine ⟨fun i hi => ?_, ?_⟩
        · simpa only [tTop, Nat.add_right_comm i (b - p) 1] using
            ht.1 (i + (b - p)) (by omega)
        · simpa only [tTop, show p - 1 + (b - p) = b - 1 by omega] using ht.2
      have hPpre :
          ((List.range p).map fun i => morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten ++
            [(t (b - p)).2] <+: morphIterate η p [u (-1)] := by
        have h := IsLetterAdmissibleSequence.expansion_prefix η tTop (p - 1) (u (-1)) htTop
        rw [Nat.sub_add_cancel hp] at h
        have hrev : (List.range p).reverse = (List.range p).map (fun i => p - 1 - i) := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            simp only [List.getElem_reverse, List.length_range, List.getElem_range,
              List.getElem_map]
        rw [hrev, List.map_map] at h
        have hmap : ((List.range p).map
            ((fun j => morphIterate η j (tTop j).1) ∘ fun i => p - 1 - i)) =
            ((List.range p).map fun i => morphIterate η (p - 1 - i) (t (b - 1 - i)).1) := by
          apply List.map_congr_left
          intro i hi
          have hi' := List.mem_range.mp hi
          simp only [Function.comp_apply, tTop, show p - 1 - i + (b - p) = b - 1 - i by omega]
        rw [hmap] at h
        simpa only [tTop, Nat.zero_add] using h
      obtain ⟨tail, htail_eq⟩ := hPpre
      have htail_ne : tail ≠ [] := by
        intro hnil
        rw [hnil, List.append_nil] at htail_eq
        exact htop' htail_eq
      obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil htail_ne
      have htail_pos : 1 ≤ (morphIterate η (b - p) (c :: cs)).length := by
        have hfirst : [c] <+: c :: cs := ⟨cs, rfl⟩
        have hlen := (morphIterate_prefix hfirst η (b - p)).length_le
        have hc := List.length_pos_iff.mpr
          (morphIterate_singleton_ne_nil hu.1.isNonErasing (b - p) c)
        exact hc.trans_le hlen
      have hLb : (morphIterate η b [u (-1)]).length =
          (morphIterate η (b - p)
            (((List.range p).map fun i =>
              morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten)).length +
          (morphIterate η (b - p) [(t (b - p)).2]).length +
          (morphIterate η (b - p) (c :: cs)).length := by
        have hmb : morphIterate η b [u (-1)] =
            morphIterate η (b - p) (morphIterate η p [u (-1)]) := by
          rw [← morphIterate_add, Nat.add_sub_cancel' hpb]
        rw [hmb, ← htail_eq, morphIterate_append, morphIterate_append,
          List.length_append, List.length_append]
      have hrem_le :
          ((List.range (b - p)).reverse.map fun j => morphIterate η j (t j).1).flatten.length + 1 ≤
            (morphIterate η (b - p) [(t (b - p)).2]).length := by
        by_cases hbp : b = p
        · simp [hbp, morphIterate_zero]
        · have hbp_pos : 0 < b - p := by omega
          have hbot : IsLetterAdmissibleSequence η (t (b - p)).2 t (b - p - 1) := by
            refine ⟨fun i hi => ht.1 i (by omega), ?_⟩
            simpa only [Nat.sub_add_cancel hbp_pos] using ht.1 (b - p - 1) (by omega)
          have hbot_pre := IsLetterAdmissibleSequence.expansion_prefix η t (b - p - 1)
            (t (b - p)).2 hbot
          rw [Nat.sub_add_cancel hbp_pos] at hbot_pre
          simpa only [List.length_append, List.length_singleton] using hbot_pre.length_le
      have hw_len : w.length =
          (morphIterate η (b - p)
            (((List.range p).map fun i =>
              morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten)).length +
          ((List.range (b - p)).reverse.map fun j => morphIterate η j (t j).1).flatten.length := by
        dsimp only [w]
        rw [expansion_split η hpb t, List.length_append]
      omega
    have hrep : IsDumontThomasRep η u p q
        (1 :: (List.range b).reverse.map fun j => (t j).1.length) := by
      have hof := IsDumontThomasRep.of_neg_offset hper hb hd ht htop' hbound
      change IsDumontThomasRep η u p ((w.length : ℤ) - (morphIterate η b [u (-1)]).length) _ at hof
      rwa [hw] at hof
    refine ⟨hrep, ?_⟩
    refine ⟨fun i hi => hs.1 i (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel hp, hlet] using hs.1 (p - 1) (by dsimp [b] at hb; omega)
  refine ⟨?_, htrunc⟩
  have h := IsLetterAdmissibleSequence.expansion_prefix η s (p - 1) (u q) htrunc.2
  rw [Nat.sub_add_cancel hp] at h
  dsimp only [r]
  rw [← hNletter, ← length_flatten_map_reverse_range p (fun j => morphIterate η j (s j).1)]
  exact terminal h

end

end MetaMathlibExt
