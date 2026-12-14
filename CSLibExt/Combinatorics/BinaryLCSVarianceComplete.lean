/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.BinaryChvatalSankoff
public import MathlibExt.Probability.EfronStein

/-!
# Linear variance upper bound for binary LCS

This module proves Steele's (1986) / Houdré–Işlak's (2023) linear variance bound
$\mathrm{Var}(\mathrm{LCS}(X, Y)) \le n / 2$ for two independent uniform binary strings
$X, Y \in \{0, 1\}^n$ ($n \ge 1$). We view $(X, Y)$ as $2n$ independent $\mathrm{Bernoulli}(1/2)$
coordinates, show that flipping any single bit changes $\mathrm{LCS}(X, Y)$ by at most $1$, and
apply `MathlibExt.Probability.EfronStein.efron_stein_finite_iid_general`.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

noncomputable section

/-- Symmetry of `lcsLength`. -/
private lemma lcsLength_comm {n : ℕ} (x y : BinaryString n) :
    lcsLength x y = lcsLength y x := by
  have hle : ∀ u v : BinaryString n, lcsLength u v ≤ lcsLength v u := by
    intro u v
    obtain ⟨z, ⟨hz1, hz2⟩, hlen, _⟩ := exists_longestCommonSubsequence u v
    rw [← hlen]
    exact (lcsLength_isGreatest v u).2 ⟨z, ⟨hz2, hz1⟩, rfl⟩
  exact le_antisymm (hle x y) (hle y x)

/-- Splitting a list of length $n$ at index $i : \mathrm{Fin}\,n$ into prefix, $i$-th element, and
suffix. -/
private lemma ofFn_split {n : ℕ} (x : BinaryString n) (i : Fin n) :
    List.ofFn x =
      (List.ofFn x).take i.val ++ [x i] ++ (List.ofFn x).drop (i.val + 1) := by
  have h1 := (List.take_append_drop i.val (List.ofFn x)).symm
  have hlt : i.val < (List.ofFn x).length := by simp
  have hdrop : (List.ofFn x).drop i.val =
      (List.ofFn x)[i.val]'hlt :: (List.ofFn x).drop (i.val + 1) :=
    List.drop_eq_getElem_cons hlt
  have hget : (List.ofFn x)[i.val]'hlt = x i := by simp
  rw [hdrop, hget] at h1
  simpa [List.append_assoc] using h1

/-- Updating coordinate $i$ leaves the prefix before $i$ and suffix after $i$ unchanged. -/
private lemma ofFn_update_split {n : ℕ} (x : BinaryString n) (i : Fin n) (b : Bool) :
    List.ofFn (Function.update x i b) =
      (List.ofFn x).take i.val ++ [b] ++ (List.ofFn x).drop (i.val + 1) := by
  rw [ofFn_split (Function.update x i b) i, Function.update_self]
  have htake : (List.ofFn (Function.update x i b)).take i.val = (List.ofFn x).take i.val := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_take, List.length_ofFn] at hk1
      simp only [List.getElem_take, List.getElem_ofFn]
      have hki : (⟨k, by omega⟩ : Fin n) ≠ i := by
        intro heq
        have : k = i.val := congrArg Fin.val heq
        omega
      exact Function.update_of_ne hki b x
  have hdrop : (List.ofFn (Function.update x i b)).drop (i.val + 1) =
      (List.ofFn x).drop (i.val + 1) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_drop, List.length_ofFn] at hk1
      simp only [List.getElem_drop, List.getElem_ofFn]
      have hki : (⟨i.val + 1 + k, by omega⟩ : Fin n) ≠ i := by
        intro heq
        have : i.val + 1 + k = i.val := congrArg Fin.val heq
        omega
      exact Function.update_of_ne hki b x
  rw [htake, hdrop]

/-- Changing a single bit in the first string increases `lcsLength` by at most $1$. -/
private lemma lcsLength_update_left_le {n : ℕ} (x y : BinaryString n) (i : Fin n) (b : Bool) :
    lcsLength (Function.update x i b) y ≤ lcsLength x y + 1 := by
  obtain ⟨z, ⟨hzx, hzy⟩, hlen, _⟩ := exists_longestCommonSubsequence (Function.update x i b) y
  rw [ofFn_update_split x i b, List.append_assoc] at hzx
  obtain ⟨z₁, z₂₃, rfl, hz1, hz23⟩ := List.sublist_append_iff.mp hzx
  obtain ⟨z₂, z₃, rfl, hz2, hz3⟩ := List.sublist_append_iff.mp hz23
  have hz2_len : z₂.length ≤ 1 := by
    simpa using hz2.length_le
  have hsub_x : (z₁ ++ z₃).Sublist (List.ofFn x) := by
    rw [ofFn_split x i, List.append_assoc]
    exact hz1.append (List.Sublist.trans hz3 (List.sublist_append_right [x i] _))
  have hsub_y : (z₁ ++ z₃).Sublist (List.ofFn y) := by
    have h13 : (z₁ ++ z₃).Sublist (z₁ ++ (z₂ ++ z₃)) :=
      List.Sublist.refl z₁ |>.append (List.sublist_append_right z₂ z₃)
    exact h13.trans hzy
  have hle : (z₁ ++ z₃).length ≤ lcsLength x y :=
    (lcsLength_isGreatest x y).2 ⟨z₁ ++ z₃, ⟨hsub_x, hsub_y⟩, rfl⟩
  rw [← hlen]
  simp only [List.length_append] at hle ⊢
  omega

/-- Changing a single bit in the first string changes `lcsLength` by at most $1$. -/
private lemma abs_lcsLength_update_left_le {n : ℕ} (x y : BinaryString n) (i : Fin n) (b : Bool) :
    |(lcsLength x y : ℝ) - (lcsLength (Function.update x i b) y : ℝ)| ≤ 1 := by
  have h1 : lcsLength (Function.update x i b) y ≤ lcsLength x y + 1 :=
    lcsLength_update_left_le x y i b
  have h2 : lcsLength x y ≤ lcsLength (Function.update x i b) y + 1 := by
    have := lcsLength_update_left_le (Function.update x i b) y i (x i)
    rwa [Function.update_idem, Function.update_eq_self] at this
  have h1r : (lcsLength (Function.update x i b) y : ℝ) ≤ (lcsLength x y : ℝ) + 1 := by
    exact_mod_cast h1
  have h2r : (lcsLength x y : ℝ) ≤ (lcsLength (Function.update x i b) y : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- Equivalence between `Fin (n + n) → Bool` and `BinaryStringPair n`. -/
private def pairEquiv (n : ℕ) : (Fin (n + n) → Bool) ≃ BinaryStringPair n where
  toFun z := (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd n i))
  invFun p := Fin.addCases p.1 p.2
  left_inv z := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact Fin.addCases_left i
    · exact Fin.addCases_right i
  right_inv p := by
    ext i
    · dsimp only; exact Fin.addCases_left i
    · dsimp only; exact Fin.addCases_right i

/-- Updating a coordinate in `Fin (n + n) → Bool` changes `lcsLength` by at most $1$. -/
private lemma sq_diff_update_le_one (n : ℕ) (z : Fin (n + n) → Bool) (i : Fin (n + n)) (a : Bool) :
    ((lcsLength (pairEquiv n z).1 (pairEquiv n z).2 : ℝ) -
      (lcsLength (pairEquiv n (Function.update z i a)).1
        (pairEquiv n (Function.update z i a)).2 : ℝ)) ^ 2 ≤ 1 := by
  have habs : |(lcsLength (pairEquiv n z).1 (pairEquiv n z).2 : ℝ) -
      (lcsLength (pairEquiv n (Function.update z i a)).1
        (pairEquiv n (Function.update z i a)).2 : ℝ)| ≤ 1 := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · have h1 : (pairEquiv n (Function.update z (Fin.castAdd n k) a)).1 =
          Function.update (pairEquiv n z).1 k a := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp [pairEquiv]
        · have hne : Fin.castAdd n j ≠ Fin.castAdd n k := fun h =>
            hjk (Fin.ext (by simpa [Fin.ext_iff] using h))
          change Function.update z (Fin.castAdd n k) a (Fin.castAdd n j) =
            Function.update (fun i => z (Fin.castAdd n i)) k a j
          rw [Function.update_of_ne hne, Function.update_of_ne hjk]
      have h2 : (pairEquiv n (Function.update z (Fin.castAdd n k) a)).2 = (pairEquiv n z).2 := by
        ext j
        have hne : Fin.natAdd n j ≠ Fin.castAdd n k := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        dsimp only [pairEquiv]
        exact Function.update_of_ne hne a z
      rw [h1, h2]
      exact abs_lcsLength_update_left_le (pairEquiv n z).1 (pairEquiv n z).2 k a
    · have h1 : (pairEquiv n (Function.update z (Fin.natAdd n k) a)).1 = (pairEquiv n z).1 := by
        ext j
        have hne : Fin.castAdd n j ≠ Fin.natAdd n k := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        dsimp only [pairEquiv]
        exact Function.update_of_ne hne a z
      have h2 : (pairEquiv n (Function.update z (Fin.natAdd n k) a)).2 =
          Function.update (pairEquiv n z).2 k a := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp [pairEquiv]
        · have hne : Fin.natAdd n j ≠ Fin.natAdd n k := fun h =>
            hjk (Fin.ext (by simpa [Fin.ext_iff] using h))
          change Function.update z (Fin.natAdd n k) a (Fin.natAdd n j) =
            Function.update (fun i => z (Fin.natAdd n i)) k a j
          rw [Function.update_of_ne hne, Function.update_of_ne hjk]
      rw [h1, h2, lcsLength_comm (pairEquiv n z).1 (pairEquiv n z).2,
        lcsLength_comm (pairEquiv n z).1 (Function.update (pairEquiv n z).2 k a)]
      exact abs_lcsLength_update_left_le (pairEquiv n z).2 (pairEquiv n z).1 k a
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa [sq_abs] using hsq

/-- **Linear variance upper bound for binary LCS.** Let $n \in \mathbb{N}$ with $n \ge 1$,
and choose $X$ and $Y$ independently and uniformly from $\{0,1\}^n$. If
$L_n = \mathrm{LCS}(X,Y)$ is the length of a longest common subsequence, then
$\mathrm{Var}(L_n) \le n/2$.

Here $\mu_n = \mathbb{E}[L_n]$ is `expectedLCSLength n`, and the population variance is
$4^{-n} \sum_{(x,y) \in (\{0,1\}^n)^2} (\mathrm{LCS}(x,y) - \mu_n)^2$.
Uniform averaging over all ordered binary-string pairs encodes independence and uniformity.

Sources: J. Michael Steele, "An Efron–Stein Inequality for Nonsymmetric Statistics",
The Annals of Statistics (1986),
https://repository.upenn.edu/entities/publication/19ff7ab0-0ee2-47a7-9ea2-b499cd921ae2;
Christian Houdré and Ümit Işlak, "A Central Limit Theorem for the Length of the Longest Common
Subsequences in Random Words", Electron. J. Probab. 28 (2023), 1–24,
https://doi.org/10.1214/22-EJP894, author copy https://arxiv.org/abs/1408.1559v6,
§1, equation (1.4), specialized to $p_1 = p_2 = 1/2$. -/
theorem linearVarianceUpperBound_wanted (n : ℕ) (hn : 1 ≤ n) :
    (∑ pair ∈ uniformBinaryStringPairs n,
        ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength n) ^ 2) /
      (Fintype.card (BinaryStringPair n) : ℝ) ≤ (n : ℝ) / 2 := by
  have _ := hn
  let p : Bool → ℝ := fun _ => (1 / 2 : ℝ)
  have hp_nn : ∀ b : Bool, 0 ≤ p b := fun _ => by norm_num [p]
  have hp_sum : ∑ b : Bool, p b = 1 := by norm_num [p]
  let f : (Fin (n + n) → Bool) → ℝ := fun z =>
    (lcsLength (pairEquiv n z).1 (pairEquiv n z).2 : ℝ)
  have hcard : (Fintype.card (BinaryStringPair n) : ℝ) = (2 : ℝ) ^ (n + n) := by
    simp [BinaryStringPair, BinaryString, pow_add]
  have hw : ∀ z : Fin (n + n) → Bool,
      (∏ j : Fin (n + n), p (z j)) = (Fintype.card (BinaryStringPair n) : ℝ)⁻¹ := by
    intro z
    rw [hcard]
    simp [p]
  have hμ : (∑ z : Fin (n + n) → Bool, (∏ j : Fin (n + n), p (z j)) * f z) =
      expectedLCSLength n := by
    simp_rw [hw, ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    exact Equiv.sum_comp (pairEquiv n) (fun pair => (lcsLength pair.1 pair.2 : ℝ))
  have hvar :
      (∑ z : Fin (n + n) → Bool,
          (∏ j : Fin (n + n), p (z j)) * (f z - expectedLCSLength n) ^ 2) =
      (∑ pair ∈ uniformBinaryStringPairs n,
          ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength n) ^ 2) /
        (Fintype.card (BinaryStringPair n) : ℝ) := by
    simp_rw [hw, ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    exact Equiv.sum_comp (pairEquiv n)
      (fun pair => ((lcsLength pair.1 pair.2 : ℝ) - expectedLCSLength n) ^ 2)
  have hes := MathlibExt.Probability.EfronStein.efron_stein_finite_iid_general p hp_nn hp_sum f
  dsimp only at hes
  rw [hμ, hvar] at hes
  have hinner : ∀ (i : Fin (n + n)) (z : Fin (n + n) → Bool),
      ∑ a : Bool, (∏ j : Fin (n + n), p (z j)) * p a *
          (f z - f (Function.update z i a)) ^ 2 ≤
        (∏ j : Fin (n + n), p (z j)) * (1 / 2 : ℝ) := by
    intro i z
    have hsplit : ∑ a : Bool, (∏ j : Fin (n + n), p (z j)) * p a *
          (f z - f (Function.update z i a)) ^ 2 =
        (∏ j : Fin (n + n), p (z j)) * p (z i) * (f z - f (Function.update z i (z i))) ^ 2 +
        (∏ j : Fin (n + n), p (z j)) * p (!(z i)) *
          (f z - f (Function.update z i (!(z i)))) ^ 2 := by
      rw [Fintype.sum_bool]
      cases hzi : z i
      · rw [Bool.not_false, add_comm]
      · rw [Bool.not_true]
    rw [hsplit, Function.update_eq_self, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
    have hdiff := sq_diff_update_le_one n z i (!(z i))
    have hwnn : 0 ≤ (∏ j : Fin (n + n), p (z j)) * p (!(z i)) :=
      mul_nonneg (Finset.prod_nonneg fun j _ => hp_nn (z j)) (hp_nn (!(z i)))
    calc (∏ j : Fin (n + n), p (z j)) * p (!(z i)) *
            (f z - f (Function.update z i (!(z i)))) ^ 2
        ≤ (∏ j : Fin (n + n), p (z j)) * p (!(z i)) * 1 :=
          mul_le_mul_of_nonneg_left hdiff hwnn
      _ = (∏ j : Fin (n + n), p (z j)) * (1 / 2 : ℝ) := by simp [p]
  have hsum_w : ∑ z : Fin (n + n) → Bool, (∏ j : Fin (n + n), p (z j)) = 1 := by
    have hcard_z : (Fintype.card (Fin (n + n) → Bool) : ℝ) = (2 : ℝ) ^ (n + n) := by simp
    simp_rw [hw, hcard]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_z]
    exact mul_inv_cancel₀ (by positivity)
  have hbound :
      (1 / 2 : ℝ) * ∑ i : Fin (n + n), ∑ z : Fin (n + n) → Bool, ∑ a : Bool,
          (∏ j : Fin (n + n), p (z j)) * p a * (f z - f (Function.update z i a)) ^ 2 ≤
        (n : ℝ) / 2 := by
    have hstep1 :
        ∑ i : Fin (n + n), ∑ z : Fin (n + n) → Bool, ∑ a : Bool,
            (∏ j : Fin (n + n), p (z j)) * p a * (f z - f (Function.update z i a)) ^ 2 ≤
          ∑ _i : Fin (n + n), ∑ z : Fin (n + n) → Bool,
            (∏ j : Fin (n + n), p (z j)) * (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => hinner i z
    have hstep2 :
        ∑ _i : Fin (n + n), ∑ z : Fin (n + n) → Bool,
            (∏ j : Fin (n + n), p (z j)) * (1 / 2 : ℝ) = (n : ℝ) := by
      have hconst : ∑ z : Fin (n + n) → Bool, (∏ j : Fin (n + n), p (z j)) * (1 / 2 : ℝ) =
          1 / 2 := by
        rw [← Finset.sum_mul, hsum_w, one_mul]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hconst]
      push_cast
      ring
    linarith
  exact hes.trans hbound

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
