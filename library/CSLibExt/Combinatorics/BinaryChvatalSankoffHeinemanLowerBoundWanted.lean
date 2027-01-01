/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.BinaryChvatalSankoff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CSLibExt.Combinatorics.BinaryChvatalSankoffHeinemanLowerBound.States

/-!
# A lower bound for the binary Chvátal–Sankoff constant

The limit inferior of the expected longest common subsequence length divided by the common
word length is at least $0.792665992$ for independent, uniformly distributed binary words.

Each active row of the certificate encodes two boundaries of a band of LCS scores and a bounded
potential. The kernel checks `checkFalse` and `checkTrue` certify the successor rows for the
two possible next bits. `checkValue` certifies that the sum of the two score gains, adjusted
by the changes in potential, is at least $51949/65536$. Together these conditions give a
block estimate for the expected scores in both orders of the word lengths, with the stated
lower bound in the limit for equal lengths.

## Certificate tables

The certificate is a set of packed columns, one bit for each of $2^{18}$ rows. They list the active
rows, the two boundaries, the $19$ bits of the potential, the slack in the potential inequality,
and, for each possible next bit, a network of row swaps and copies giving the successor rows, with
masks that say where the boundaries are exchanged or complemented.

The module `States` lists the states behind the active rows, and `Generate` recomputes all other
columns from that list. The proof does not depend on how the tables were found: any tables of this
shape that pass the checks collected in `certificate` give the same bound.
-/

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band
private abbrev Word := List Bool
private abbrev Edge := List (Bool × Bool)
private abbrev Score := Word → Word → ℝ

private def Covers (f : Score) (w : Word) : Prop :=
  ∀ (x y z : Word), z.Sublist (w ++ x) → z.Sublist y → (z.length : ℝ) ≤ f x y

private def rev (f : Score) : Score := fun x y => f y x

private def Fit (f : Score) (w : Word) : Edge → Prop
  | [] => Covers f w
  | (b,p)::l => Covers f w ∧ Fit (fun x y => f x y + p.toNat) (b::w) l

private lemma Fit.base {f : Score} {w : Word} {l : Edge} (h : Fit f w l) : Covers f w := by
  cases l with
  | nil => exact h
  | cons a l => exact h.1

private lemma Fit.cut {f : Score} {w : Word} {l k : Edge} (h : Fit f w l) (hkl : k <+: l) :
    Fit f w k := by
  obtain ⟨v,rfl⟩ := hkl
  induction k generalizing f w with
  | nil => exact h.base
  | cons a k ih => exact ⟨h.1, ih h.2⟩

private lemma Covers.rev {f : Score} (h : Covers f []) : Covers (Band.rev f) [] :=
  fun x y z u v => h y x z v u

private def step (d : Bool) : Edge → Bool × Edge
  | [] => (false, [])
  | (b,p)::l =>
    let (u,k) := step d l
    let h := !p && (u || b == d)
    (h, (b, (p || h) && !u)::k)

private lemma Fit.stepFit {f : Score} {w : Word} {l : Edge} (hf : Fit f w l) (d : Bool) :
    Fit (fun x y => f x (d::y) - (step d l).1.toNat) w (step d l).2 := by
  induction l generalizing f w with
  | nil =>
    intro x y z a b
    simpa [step] using hf.base x (d::y) z a (b.cons d)
  | cons a l ih =>
    rcases a with ⟨b,p⟩
    have ht := ih hf.2
    cases hs : step d l with
    | mk u k =>
      rw [hs] at ht
      simp only [step, hs, Fit]
      constructor
      · intro x y z hx hy
        have h0 := hf.base x (d::y) z hx (hy.cons d)
        cases p with
        | true => simpa using h0
        | false =>
          cases u with
          | true => simpa using ht.base x y z (hx.cons b) hy
          | false =>
            by_cases he : b = d
            · subst b
              have h := hf.2.base x (d::y) (d::z) (hx.cons_cons d) (hy.cons_cons d)
              simp at h ⊢
              linarith
            · simpa [show (b == d) = false from beq_eq_false_iff_ne.mpr he] using h0
      · convert ht using 1
        funext x y
        cases p <;> cases u <;> simp

private lemma Fit.extend {f : Score} {w : Word} {l : Edge} (hf : Fit f w l) (d : Bool) :
    Fit (fun x y => f (d::x) y) (w ++ [d]) l := by
  have hb : Covers (fun x y => f (d::x) y) (w ++ [d]) := fun x y z a b =>
    hf.base _ _ _ (by simpa using a) b
  induction l generalizing f w with
  | nil => exact hb
  | cons a l ih =>
    refine ⟨hb, ih hf.2 ?_⟩
    intro x y z hx hy
    exact hf.2.base _ _ _ (by simpa using hx) hy

private def neg (f : Score) : Score := fun x y => f (x.map (!·)) (y.map (!·))
private def bar (l : Edge) : Edge := l.map fun (b,p) => (!b,p)

private lemma Fit.negFit {f : Score} {w : Word} {l : Edge} (hf : Fit f w l) :
    Fit (neg f) (w.map (!·)) (bar l) := by
  induction l generalizing f w
  all_goals
    have hb : Covers (neg f) (w.map (!·)) := by
      intro x y z hx hy
      have h := hf.base (x.map (!·)) (y.map (!·)) (z.map (!·))
        (by simpa [Function.comp_def] using hx.map (!·)) (hy.map (!·))
      simpa [neg] using h
  · exact hb
  · rename_i a l ih
    exact ⟨hb, ih hf.2⟩

private def Fits (f : Score) (a b : Edge) : Prop := Fit f [] a ∧ Fit (rev f) [] b

private lemma advance {f : Score} {a b : Edge} (hf : Fits f a b) (d : Bool) :
    Fits (fun x y => f x (d::y) - (step d a).1.toNat) (step d a).2 ((d,(step d a).1)::b) := by
  have ha := hf.1.stepFit d
  refine ⟨ha, ha.base.rev, ?_⟩
  simp only [rev, sub_add_cancel]
  exact hf.2.extend d
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band
noncomputable section

private def avg (f : Score) (m n : ℕ) : ℝ :=
  (∑ x : BinaryString m, ∑ y : BinaryString n, f (List.ofFn x) (List.ofFn y)) /
    ((Fintype.card (BinaryString m) : ℝ) * Fintype.card (BinaryString n))

private lemma avg_rev (f : Score) (m n : ℕ) : avg (rev f) m n = avg f n m := by
  unfold avg rev
  rw [Finset.sum_comm, mul_comm]

private lemma avg_neg (f : Score) (m n : ℕ) : avg (neg f) m n = avg f m n := by
  let flip (k : ℕ) : BinaryString k ≃ BinaryString k :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp }
  unfold avg neg
  congr 1
  apply Fintype.sum_equiv (flip m)
  intro x
  apply Fintype.sum_equiv (flip n)
  intro y
  simp [List.map_ofFn, Function.comp_def, flip]

private lemma avg_sub (f : Score) (m n : ℕ) (c : ℝ) :
    avg (fun x y => f x y - c) m n = avg f m n - c := by
  simp only [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : (0 : ℝ) < Fintype.card (BinaryString m) := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card (BinaryString n) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

private lemma avg_split (f : Score) (m n : ℕ) :
    2 * avg f m (n+1) = avg (fun x y => f x (false::y)) m n +
      avg (fun x y => f x (true::y)) m n := by
  let e : Bool × BinaryString n ≃ BinaryString (n+1) := Fin.consEquiv (fun _ => Bool)
  have h (x : Word) : (∑ y : BinaryString (n+1), f x (List.ofFn y)) =
      (∑ y : BinaryString n, f x (false::List.ofFn y)) +
      ∑ y : BinaryString n, f x (true::List.ofFn y) := by
    rw [← Equiv.sum_comp e (fun y => f x (List.ofFn y)), Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm]
    simp [e, Fin.consEquiv]
  simp only [avg, h, Finset.sum_add_distrib, ← Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

private def best : Score := fun x y =>
  (Cslib.Algorithms.Lean.longestCommonSubsequence x y).ret.1

private lemma best_spec (x y : Word) : ∃ z : Word, z.Sublist x ∧ z.Sublist y ∧
    (z.length : ℝ) = best x y ∧ ∀ w : Word, w.Sublist x → w.Sublist y → w.length ≤ z.length := by
  have h := Cslib.Algorithms.Lean.longestCommonSubsequence_correct x y
  let r := (Cslib.Algorithms.Lean.longestCommonSubsequence x y).ret
  change r.2.length = r.1 ∧ r.2.Sublist x ∧ r.2.Sublist y ∧
    (∀ z : Word, z.Sublist x → z.Sublist y → z.length ≤ r.2.length) at h
  exact ⟨r.2,h.2.1,h.2.2.1,congrArg Nat.cast h.1,h.2.2.2⟩

private lemma covers_best : Covers best [] := by
  intro x y z a b
  obtain ⟨w,_,_,he,h⟩ := best_spec x y
  rw [← he]; exact Nat.cast_le.mpr (h z a b)

private lemma avg_best_le {f : Score} (h : Covers f []) (m n : ℕ) : avg best m n ≤ avg f m n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro y _
  obtain ⟨z,a,b,hz,_⟩ := best_spec (List.ofFn x) (List.ofFn y)
  rw [← hz]; exact h _ _ _ a b

private lemma avg_diag (n : ℕ) : avg best n n = expectedLCSLength n := by
  simp only [expectedLCSLength, uniformBinaryStringPairs, BinaryStringPair,
    Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rfl

private lemma avg_sym (m n : ℕ) : avg best m n = avg best n m := by
  have h (a b : ℕ) := avg_best_le covers_best.rev a b
  simp only [avg_rev] at h
  exact le_antisymm (h m n) (h n m)

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band
noncomputable section

private def Aligned (a b c e : Edge) := (c <+: a ∧ e <+: b) ∨ (c <+: bar a ∧ e <+: bar b)
private def Link (a b c e : Edge) := Aligned a b c e ∨ Aligned b a c e

private structure Machine where
  live : ℕ → Prop
  a : ℕ → Edge
  b : ℕ → Edge
  v : ℕ → ℕ
  start : live 0
  emptyA : a 0 = []
  emptyB : b 0 = []
  small : ∀ s, live s → v s ≤ 524288
  moves : ∀ s, live s → ∃ j : Bool → ℕ,
    (∀ d, live (j d) ∧ Link (step d (a s)).2 ((d,(step d (a s)).1)::b s) (a (j d)) (b (j d))) ∧
    2 * v s + 51949 ≤ v (j false) + 65536 * (step false (a s)).1.toNat +
       (v (j true) + 65536 * (step true (a s)).1.toNat)

private def pair (f : Score) (m n i j : ℕ) := avg f (m-i) (n-j) + avg f (n-i) (m-j)

private lemma transfer {a b c e : Edge} {m n k : ℕ} {r : ℝ}
    (h : Link a b c e)
    (h0 : ∀ f i j, Fits f c e → i + j = k → r ≤ pair f m n i j)
    (f : Score) (i j : ℕ) (hf : Fits f a b) (hk : i + j = k) : r ≤ pair f m n i j := by
  have aux {x y : Edge} (u : Aligned x y c e) (g : Score) (hg : Fits g x y)
      (p q : ℕ) (hp : p + q = k) : r ≤ pair g m n p q := by
    rcases u with ⟨u,v⟩|⟨u,v⟩
    · exact h0 g p q ⟨hg.1.cut u, hg.2.cut v⟩ hp
    · simpa only [pair,avg_neg] using
        h0 (neg g) p q ⟨hg.1.negFit.cut u, hg.2.negFit.cut v⟩ hp
  rcases h with u|u
  · exact aux u f hf i j hk
  · simpa only [pair,avg_rev,add_comm] using aux u (rev f) ⟨hf.2,hf.1⟩ j i (by omega)

private lemma block (M : Machine) (m n t : ℕ) (hm : t ≤ m) (hn : t ≤ n) (r : ℝ)
    (hr : ∀ i j, i + j = t → r ≤ pair best m n i j) (k : ℕ) :
    ∀ s, M.live s → ∀ f i j, Fits f (M.a s) (M.b s) → i + j + k = t →
    r + 51949 / 65536 * k + 2 * M.v s / 65536 - 16 ≤ pair f m n i j := by
  induction k with
  | zero =>
    intro s hs f i j hf hk
    have hv : (M.v s : ℝ) ≤ 524288 := by exact_mod_cast M.small s hs
    have he := add_le_add (avg_best_le hf.1.base (m-i) (n-j)) (avg_best_le hf.1.base (n-i) (m-j))
    have h := (hr i j hk).trans he
    unfold pair at *
    push_cast; linarith
  | succ k ih =>
    intro s hs f i j hf hk
    obtain ⟨z,hz,hv⟩ := M.moves s hs
    have v : 2 * (M.v s : ℝ) + 51949 ≤ M.v (z false) + 65536 * ((step false (M.a s)).1.toNat : ℝ) +
        (M.v (z true) + 65536 * ((step true (M.a s)).1.toNat : ℝ)) := by exact_mod_cast hv
    have h (d : Bool) := transfer (k := t-k) (hz d).2
      (fun g p q a b => ih (z d) (hz d).1 g p q a (by omega))
      _ i (j+1) (advance hf d) (by omega)
    have h1 := h false
    have h2 := h true
    have am := avg_split f (m-i) (n-(j+1))
    have an := avg_split f (n-i) (m-(j+1))
    rw [show n-(j+1)+1 = n-j by omega] at am
    rw [show m-(j+1)+1 = m-j by omega] at an
    simp only [pair, avg_sub, Nat.cast_succ] at h1 h2 ⊢
    linarith only [h1,h2,v,am,an]

private abbrev T : ℕ := 10000000
private def bound (m n : ℕ) : ℝ :=
  79267/100000 * ((m : ℝ)+n) - ((m : ℝ)-n)^2 / 100000000000000 - 1000000000000000

set_option maxHeartbeats 1000000 in
-- The arithmetic on both word lengths involves large rational coefficients.
private lemma linear (M : Machine) (m n : ℕ) : bound m n ≤ 2 * avg best m n := by
  induction h : m+n using Nat.strong_induction_on generalizing m n with
  | ind z ih =>
    by_cases hc : T ≤ m ∧ T ≤ n
    · have hr (i j : ℕ) (he : i + j = T) :
          bound m n - 7926700 - 1 ≤ pair best m n i j := by
        have a := ih _ (show m-i+(n-j)<z by unfold T at *; omega) (m-i) (n-j) rfl
        have b := ih _ (show n-i+(m-j)<z by unfold T at *; omega) (n-i) (m-j) rfl
        have hi : (i : ℝ)+j=10000000 := by exact_mod_cast he
        have hij : 0 ≤ (i : ℝ)*j := by positivity
        unfold pair bound at *
        rw [Nat.cast_sub (show i ≤ m by omega),Nat.cast_sub (show j ≤ n by omega)] at a
        rw [Nat.cast_sub (show i ≤ n by omega),Nat.cast_sub (show j ≤ m by omega)] at b
        linarith only [a,b,hi,congrArg (fun v : ℝ => v^2) hi,hij]
      have h0 : Fits best (M.a 0) (M.b 0) := by
        rw [M.emptyA,M.emptyB]; exact ⟨covers_best,covers_best.rev⟩
      have h1 := block M m n T hc.1 hc.2 _ hr T 0 M.start best 0 0 h0 rfl
      simp only [pair, Nat.sub_zero, avg_sym n m, T, Nat.cast_ofNat] at h1
      linarith only [h1, Nat.cast_nonneg (α := ℝ) (M.v 0)]
    · have h0 : 0 ≤ avg best m n := by
        exact div_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          (by positivity)
      push Not at hc
      have hl : (m : ℝ) < 10000000 ∨ (n : ℝ) < 10000000 := by
        exact_mod_cast (show m < 10000000 ∨ n < 10000000 by unfold T at *; omega)
      unfold bound
      rcases hl with hl|hl
      · linarith [sq_nonneg ((m : ℝ)-n+50000000000000), Nat.cast_nonneg (α := ℝ) n]
      · linarith [sq_nonneg ((m : ℝ)-n-50000000000000), Nat.cast_nonneg (α := ℝ) m]

private lemma doneBound (M : Machine) : (792665992 : ℝ) / 1000000000 ≤ C31a := by
  apply Filter.le_liminf_of_le
    ((Filter.isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall fun n =>
        (normalizedExpectedLCS_mem_Icc n).2)).isCoboundedUnder_flip)
  filter_upwards [Filter.eventually_gt_atTop 1000000000000000000000] with n hn
  have hn' : (1000000000000000000000 : ℝ) < n := by exact_mod_cast hn
  have h := linear M n n
  rw [avg_diag, bound] at h
  rw [normalizedExpectedLCS, ite_eq_right (by omega), le_div_iff₀ (by linarith : (0:ℝ) < n)]
  linarith
end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band
private abbrev Slots := List (ℕ × ℕ × ℕ)

private def decode (i : ℕ) : Slots → Edge
  | [] => []
  | (a,b,p)::l => if a.testBit i then (b.testBit i, p.testBit i)::decode i l else []

private def advanceCols (o d : ℕ) : Slots → ℕ × Slots
  | [] => (0, [])
  | (a,b,p)::l =>
    let (u,k) := advanceCols o d l
    let h := a &&& (o ^^^ p) &&& (u ||| (o ^^^ (b ^^^ d)))
    (h,(a,b,(p ||| h) &&& (o ^^^ u))::k)

private lemma advanceCols_spec (i o d : ℕ) (ho : o.testBit i = true) (l : Slots) :
    ((advanceCols o d l).1.testBit i, decode i (advanceCols o d l).2) =
      step (d.testBit i) (decode i l) := by
  induction l with
  | nil => simp [advanceCols,step,decode]
  | cons t l ih =>
    rcases t with ⟨a,b,p⟩
    cases ha : a.testBit i
    · simp [decode, step, advanceCols, ha, Nat.testBit_and]
    · simp only [decode, ha, ↓reduceIte, step, ← ih, advanceCols, Nat.testBit_and,
        Nat.testBit_or, Nat.testBit_xor, ho]
      cases b.testBit i <;> cases d.testBit i <;> simp

private def flipCols (m : ℕ) (l : Slots) : Slots := l.map fun (a,b,p) => (a,b ^^^ m,p)
private lemma flipCols_spec (i m : ℕ) (l : Slots) :
    decode i (flipCols m l) = if m.testBit i then bar (decode i l) else decode i l := by
  induction l with
  | nil => simp [decode,flipCols,bar]
  | cons t l ih =>
    rcases t with ⟨a,b,p⟩
    change decode i ((a,b ^^^ m,p)::flipCols m l) = _
    cases ha : a.testBit i <;> cases hm : m.testBit i <;>
      simp [decode,ih,ha,hm,Nat.testBit_xor,bar]

private def mismatch : Slots → Slots → ℕ
  | [], _ => 0
  | (v,_,_)::_, [] => v
  | (v,b,p)::l, (w,c,q)::k =>
    (v &&& ((v ^^^ w) ||| (b ^^^ c) ||| (p ^^^ q))) ||| mismatch l k

private lemma mismatch_spec (i : ℕ) (l k : Slots) (h : (mismatch l k).testBit i = false) :
    decode i l <+: decode i k := by
  induction l generalizing k with
  | nil => exact List.nil_prefix
  | cons t l ih =>
    rcases t with ⟨v,b,p⟩
    cases hv : v.testBit i
    · simp [decode,hv]
    cases k with
    | nil => simp [mismatch,hv] at h
    | cons u k =>
      rcases u with ⟨w,c,q⟩
      simp only [mismatch, Nat.testBit_or, Nat.testBit_and, hv, Nat.testBit_xor, Bool.true_bne,
        Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
        bne_eq_false_iff_eq] at h
      obtain ⟨⟨⟨hw,hb⟩,hp⟩,ht⟩ := h
      simp [decode,hv,hw,hb,hp,ih k ht]

private abbrev Bits := List ℕ
private def amount (i : ℕ) : Bits → ℕ
  | [] => 0
  | x::l => (x.testBit i).toNat + 2 * amount i l

private lemma amount_bound (i : ℕ) (l : Bits) : amount i l < 2^l.length := by
  induction l with
  | nil => simp [amount]
  | cons a l ih =>
    rw [amount,List.length_cons,pow_succ]
    cases a.testBit i <;> simp <;> omega

private def plus : Bits → Bits → ℕ → Bits
  | [], l, c => if l.isEmpty then [c] else []
  | _::_, [], _ => []
  | x::l, y::k, c => ((x ^^^ y) ^^^ c)::plus l k ((x &&& y) ||| ((x ^^^ y) &&& c))

private lemma plus_spec (i : ℕ) (l k : Bits) (c : ℕ) (h : l.length = k.length) :
    amount i (plus l k c) = amount i l + amount i k + (c.testBit i).toNat := by
  induction l generalizing k c with
  | nil => cases k <;> simp_all [amount,plus]
  | cons x l ih =>
    cases k with
    | nil => simp at h
    | cons y k =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [plus, amount, ih _ _ h, amount, amount]
      simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

private def same : Bits → Bits → ℕ
  | x::l, y::k => (x ^^^ y) ||| same l k
  | _,_ => 0
private lemma same_spec (i : ℕ) (l k : Bits) (h : l.length = k.length)
    (he : (same l k).testBit i = false) : amount i l = amount i k := by
  induction l generalizing k with
  | nil => cases k <;> simp_all
  | cons x l ih =>
    cases k with
    | nil => simp at h
    | cons y k =>
      simp [same,Nat.testBit_xor,Nat.testBit_or] at he
      simp [amount, he.1, ih k (by simpa using h) he.2]

private def cst (o x n : ℕ) : Bits := (List.range n).map fun k => if x.testBit k then o else 0
private lemma cst_spec {o i : ℕ} (ho : o.testBit i = true) :
    amount i (cst o 51949 20) = 51949 := by
  have h0 : (0:ℕ).testBit i = false := by simp
  change amount i [o,0,o,o,0,o,o,o,0,o,0,o,0,0,o,o,0,0,0,0] = _
  simp [amount,ho]

private def gain (g : ℕ) : Bits := List.replicate 16 0 ++ [g,0,0]
private lemma gain_spec (i g : ℕ) : amount i (gain g) = 65536 * (g.testBit i).toNat := by
  change amount i [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,g,0,0] = _
  simp [amount]; ring

end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

private abbrev Net := List (ℕ × ℕ × Bool)

private def pick (d mask : ℕ) (both : Bool) (i : ℕ) :=
  if i ≥ d ∧ mask.testBit (i-d) then i-d else
  if both && mask.testBit i then d+i else i

-- The permutation gates have disjoint ends. To avoid an assumption on the masks,
-- let the upper end take precedence if two gates overlap.
private def gate (d mask : ℕ) (both : Bool) (x : ℕ) : ℕ :=
  let t := (x ^^^ (x >>> d)) &&& mask
  (x ^^^ (t <<< d)) ^^^ (if both then t ^^^ (t &&& (mask <<< d)) else 0)

private lemma gate_spec (d mask : ℕ) (both : Bool) (x i : ℕ) :
    (gate d mask both x).testBit i = x.testBit (pick d mask both i) := by
  unfold gate pick
  by_cases hd : i ≥ d
  all_goals
    cases both <;> cases hm : mask.testBit (i-d) <;> cases ht : mask.testBit i <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero, Nat.testBit_xor,
        Nat.testBit_shiftLeft, ge_iff_le, hd, decide_true, decide_false, Nat.testBit_and,
        Nat.testBit_shiftRight, show d + (i - d) = max i d by omega, sup_of_le_left, hm, ht,
        Bool.and_false, Bool.bne_false, and_false, Bool.and_self, Bool.and_true, Bool.true_and,
        and_self, bne_self_eq_false, Bool.bne_self_left, Bool.false_and, and_true] <;>
      cases x.testBit (i - d) <;> cases x.testBit i <;> cases x.testBit (d + i) <;> decide

private def route : Net → ℕ → ℕ
  | [], x => x
  | (d,m,b)::l, x => gate d m b (route l x)

private def source : Net → ℕ → ℕ
  | [], i => i
  | (d,m,b)::l, i => source l (pick d m b i)

private lemma route_spec (l : Net) (x i : ℕ) : (route l x).testBit i = x.testBit (source l i) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rcases a with ⟨d,m,b⟩; rw [route,gate_spec,ih,source]

private def wire (r : Net) (l : Slots) : Slots :=
  l.map fun (a,b,p) => (route r a,route r b,route r p)
private lemma wire_spec (r : Net) (l : Slots) (i : ℕ) :
    decode i (wire r l) = decode (source r i) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rcases t with ⟨a,b,p⟩
    change decode i ((route r a,route r b,route r p)::wire r l) = _
    simp [decode,route_spec,ih]

private lemma route_amount (r : Net) (l : Bits) (i : ℕ) :
    amount i (l.map (route r)) = amount (source r i) l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [amount,route_spec,ih]

end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

private structure Table where
  o : ℕ
  a : Slots
  b : Slots
  v : Bits
private structure Path where
  net : Net
  swap : ℕ
  inv : ℕ

private def bad (t : Table) (p : Path) (d : ℕ) : ℕ :=
  let (g,k) := advanceCols t.o d t.a
  let a := flipCols p.inv k
  let b := flipCols p.inv ((t.o,d,g)::t.b)
  let c := wire p.net t.a
  let e := wire p.net t.b
  let u := mismatch c a ||| mismatch e b
  let v := mismatch c b ||| mismatch e a
  ((t.o ^^^ route p.net t.o) ||| ((t.o ^^^ p.swap) &&& u) ||| (p.swap &&& v)) &&& t.o

private lemma bad_spec (t : Table) (p : Path) (d : ℕ) (h : bad t p d = 0)
    (i : ℕ) (hi : t.o.testBit i = true) :
    t.o.testBit (source p.net i) = true ∧
    Link (step (d.testBit i) (decode i t.a)).2
      ((d.testBit i, (step (d.testBit i) (decode i t.a)).1)::decode i t.b)
      (decode (source p.net i) t.a) (decode (source p.net i) t.b) := by
  have ht := congrArg (fun x : ℕ => x.testBit i) h
  have hs := advanceCols_spec i t.o d hi t.a
  cases hm : p.swap.testBit i <;>
    simp only [bad, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hi, route_spec,
      Bool.true_bne, hm, Bool.bne_false, bne_self_eq_false, Bool.true_and, Bool.false_and,
      Bool.or_false, Bool.and_true, Nat.zero_testBit, Bool.or_eq_false_iff,
      Bool.not_eq_eq_eq_not, Bool.not_false] at ht
  · refine ⟨ht.1,Or.inl ?_⟩
    have h1 := mismatch_spec i _ _ ht.2.1
    have h2 := mismatch_spec i _ _ ht.2.2
    rw [← hs]
    cases hx : p.inv.testBit i <;>
      simp only [wire_spec, flipCols_spec, hx, Bool.false_eq_true, ↓reduceIte, decode, hi]
        at h1 h2
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩
  · refine ⟨ht.1,Or.inr ?_⟩
    have h1 := mismatch_spec i _ _ ht.2.1
    have h2 := mismatch_spec i _ _ ht.2.2
    rw [← hs]
    cases hx : p.inv.testBit i <;>
      simp only [wire_spec, flipCols_spec, hx, Bool.false_eq_true, ↓reduceIte, decode, hi]
        at h1 h2
    · exact Or.inl ⟨h1,h2⟩
    · exact Or.inr ⟨h1,h2⟩

private lemma plen (a b : Bits) (c : ℕ) (h : a.length = b.length) :
    (plus a b c).length = a.length + 1 := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [plus]
  | cons x l ih => cases b <;> simp_all [plus]

-- The potential values are in units of 2^(-16) matches.
private def payment (t : Table) (p : Path) (d : ℕ) :=
  plus (t.v.map (route p.net)) (gain (advanceCols t.o d t.a).1) 0

private def debt (t : Table) (p q : Path) (s : Bits) :=
  same (plus (plus (0::t.v) (cst t.o 51949 20) 0) (s ++ [0]) 0)
       ((plus (payment t p 0) (payment t q t.o) 0) ++ [0]) &&& t.o

private lemma amount_zero (i : ℕ) (l : Bits) : amount i (l ++ [0]) = amount i l := by
  induction l <;> simp_all [amount]

private lemma pay_spec (t : Table) (p : Path) (d i : ℕ) (hi : t.o.testBit i = true)
    (hv : t.v.length = 19) :
    amount i (payment t p d) = amount (source p.net i) t.v +
      65536 * (step (d.testBit i) (decode i t.a)).1.toNat := by
  rw [payment,plus_spec _ _ _ _ (by rw [List.length_map,hv]; rfl),route_amount,gain_spec,
    ← advanceCols_spec i t.o d hi t.a]
  simp

private lemma debt_spec (t : Table) (p q : Path) (s : Bits) (hv : t.v.length = 19)
    (hs : s.length = 20) (h : debt t p q s = 0) (i : ℕ) (hi : t.o.testBit i = true) :
    2 * amount i t.v + 51949 ≤ amount (source p.net i) t.v +
      65536 * (step false (decode i t.a)).1.toNat +
      (amount (source q.net i) t.v + 65536 * (step true (decode i t.a)).1.toNat) := by
  have h1 : (0::t.v).length = (cst t.o 51949 20).length := by rw [List.length_cons,hv]; rfl
  have h2 : (plus (0::t.v) (cst t.o 51949 20) 0).length = (s ++ [0]).length := by
    rw [plen _ _ _ h1,List.length_cons,hv,List.length_append,hs]; rfl
  have hp (r : Path) (d : ℕ) : (payment t r d).length = 20 := by
    rw [payment,plen _ _ _ (by rw [List.length_map,hv]; rfl),List.length_map,hv]
  have h3 := (hp p 0).trans (hp q t.o).symm
  have he := congrArg (fun x : ℕ => x.testBit i) h
  simp only [debt,Nat.testBit_and,hi,Bool.and_true,Nat.zero_testBit] at he
  have ht := same_spec i _ _ (by
    rw [plen _ _ _ h2,plen _ _ _ h1,List.length_cons,hv,List.length_append,plen _ _ _ h3,hp]
    rfl) he
  rw [amount_zero,plus_spec _ _ _ _ h2,plus_spec _ _ _ _ h1,amount_zero,
    plus_spec _ _ _ _ h3, pay_spec _ _ _ _ hi hv,pay_spec _ _ _ _ hi hv,
    cst_spec hi, amount] at ht
  simp [hi] at ht
  omega

private def make (t : Table) (p q : Path) (s : Bits) (hv : t.v.length = 19)
    (hs : s.length = 20) (h : debt t p q s = 0) (h0 : bad t p 0 = 0) (h1 : bad t q t.o = 0)
    (ho : t.o.testBit 0 = true) (ha : decode 0 t.a = []) (hb : decode 0 t.b = []) : Machine where
  live i := t.o.testBit i = true
  a i := decode i t.a
  b i := decode i t.b
  v i := amount i t.v
  start := ho
  emptyA := ha
  emptyB := hb
  small i _ := by have u := amount_bound i t.v; rw [hv] at u; omega
  moves i hi := by
    refine ⟨fun d => if d then source q.net i else source p.net i, ?_,
      debt_spec t p q s hv hs h i hi⟩
    rintro (_|_)
    · simpa using bad_spec t p 0 h0 i hi
    · simpa [hi] using bad_spec t q t.o h1 i hi
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

open Internal

private noncomputable def sample : Table :=
  ⟨tables.2.2.2[0]!, tables.1.1, tables.1.2, tables.2.1.1⟩
private noncomputable def remBits : Bits := tables.2.1.2
private noncomputable def path0 : Path := ⟨tables.2.2.1.1, tables.2.2.2[1]!, tables.2.2.2[2]!⟩
private noncomputable def path1 : Path := ⟨tables.2.2.1.2, tables.2.2.2[3]!, tables.2.2.2[4]!⟩

set_option maxHeartbeats 0 in
-- Checking the potential inequality reduces the full packed table in the kernel.
private theorem checkValue : debt sample path0 path1 remBits = 0 := by decide +kernel

set_option maxHeartbeats 0 in
-- Checking the transitions for false reduces the full packed table in the kernel.
private theorem checkFalse : bad sample path0 0 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
-- Checking the transitions for true reduces the full packed table in the kernel.
private theorem checkTrue : bad sample path1 sample.o = 0 := by decide +kernel

private noncomputable def certificate : Machine :=
  make sample path0 path1 remBits rfl rfl checkValue checkFalse checkTrue
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted.Band

@[expose] public section

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

noncomputable section

/-- **Statement of the Heineman et al. lower bound.** For each $n$, let $E_n$ be the expected
length of a longest common subsequence of two independent uniformly random binary strings of
length $n$, and let $C$, the binary Chvátal–Sankoff constant, be the limit inferior of $E_n / n$
as $n \to \infty$. This is the proposition $0.792665992 \le C$.

Heineman et al. obtained this computer-assisted bound; the decimal is an exact rational endpoint. -/
def heinemanLowerBound : Prop :=
  (792665992 : ℝ) / 1000000000 ≤ C31a

/-- **Heineman et al. lower bound for the binary Chvátal–Sankoff constant.** For each $n$, let
$E_n$ be the expected length of a longest common subsequence of two independent uniformly random
binary strings of length $n$, and let $C$, the binary Chvátal–Sankoff constant, be the limit
inferior of $E_n / n$ as $n \to \infty$. Then $0.792665992 \le C$.

Source: Heineman et al., arXiv:2407.10925v1 (2024), catalogue
computer-assisted lower bound `0.792665992`. Known literature result,
proved here from the certificate described in the module documentation. -/
theorem heinemanLowerBound_wanted : heinemanLowerBound := by
  exact Band.doneBound Band.certificate

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
