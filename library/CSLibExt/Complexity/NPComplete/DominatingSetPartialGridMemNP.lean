/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGridDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Sparse certificates for dominating sets on partial grids

The vertex count is binary. Only endpoints need coordinates; every other vertex can be
placed separately and must belong to the dominating set. So the certificate lists the
*complement* of the set and gives a grid position for every endpoint.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-! ### The certificate -/

private abbrev Table := List (ℕ × ℕ × ℕ)

-- The vertices outside the dominating set, and a table with rows (vertex, coordinates).
private abbrev Cert := List ℕ × Table

-- The entries of `D` are distinct, there are at least `n - K` of them, and each shares an edge
-- with a vertex outside `D`.
private def Omitted (i : DominatingSetInstance) (D : List ℕ) : Prop :=
  D.Nodup ∧ i.1 ≤ i.2.2 + D.length ∧
    ∀ v ∈ D, ∃ e ∈ i.2.1, e.1 = v ∧ e.2 ∉ D ∨ e.2 = v ∧ e.1 ∉ D

private def UnitStep (p q : ℕ × ℕ) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

-- Rows for the same vertex agree, rows for distinct vertices have distinct positions, and both
-- ends of every edge have rows, a unit step apart.
private def Drawing (E : List (ℕ × ℕ)) (g : Table) : Prop :=
  (∀ r ∈ g, ∀ s ∈ g, r.1 = s.1 ↔ r.2 = s.2) ∧
  ∀ e ∈ E, ∃ r ∈ g, ∃ s ∈ g, r.1 = e.1 ∧ s.1 = e.2 ∧ UnitStep r.2 s.2

private def Accept (z : DominatingSetInstance × Cert) : Prop :=
  DominatingSet.WellFormed z.1 ∧ 0 < z.1.2.2 ∧ z.1.2.2 ≤ z.1.1 ∧
    Omitted z.1 z.2.1 ∧ Drawing z.1.2.1 z.2.2

private instance : DecidablePred Accept := fun z => by
  unfold Accept DominatingSet.WellFormed Omitted Drawing UnitStep
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem polyAccept : PolyRaw fun z => decide (Accept z) := by
  simp only [Accept, DominatingSet.WellFormed, Omitted, Drawing, UnitStep, ← List.dedup_eq_self,
    ne_eq, Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Omissions are all incident with edges -/

public def active (i : DominatingSetInstance) : Finset (Fin i.1) :=
  Finset.univ.filter fun v => v.val ∈ i.2.1.toFinset.image Prod.fst ∪ i.2.1.toFinset.image Prod.snd

public theorem active_card (i : DominatingSetInstance) : (active i).card ≤ 2 * i.2.1.length := by
  have h := Finset.card_le_card_of_injOn (s := active i)
    (t := i.2.1.toFinset.image Prod.fst ∪ i.2.1.toFinset.image Prod.snd) Fin.val
    (fun _ hm => (Finset.mem_filter.mp hm).2) Fin.val_injective.injOn
  rw [two_mul]
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (List.toFinset_card_le _))
    (Finset.card_image_le.trans (List.toFinset_card_le _))))

public theorem ends {i : DominatingSetInstance} {u v : Fin i.1}
    (he : (u.val, v.val) ∈ i.2.1) : u ∈ active i ∧ v ∈ active i := by
  have hm := List.mem_toFinset.mpr he
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, hm, rfl⟩)⟩⟩

private theorem adj_iff {i : DominatingSetInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem Omitted.sound {i : DominatingSetInstance} {D : List ℕ}
    (hw : DominatingSet.WellFormed i) (h : Omitted i D) : DominatingSetFeasible i := by
  obtain ⟨hD, hc, h⟩ := h
  have hn : ∀ v ∈ D.toFinset, v < i.1 := fun v hv => by
    obtain ⟨e, he, h⟩ := h v (List.mem_toFinset.mp hv)
    have := hw.2 e he
    omega
  refine ⟨(D.toFinset.attachFin hn)ᶜ, ?_, fun v => or_iff_not_imp_left.mpr fun hv => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_attachFin, List.toFinset_card_of_nodup hD]
    omega
  · obtain ⟨⟨a, b⟩, he, h⟩ := h v (by simpa using hv)
    obtain ⟨ha, hb, hne, -⟩ := hw.2 _ he
    rcases h with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
    · exact ⟨⟨b, hb⟩, by simpa using hu, adj_iff.mpr ⟨Fin.ne_of_val_ne hne.symm, .inr he⟩⟩
    · exact ⟨⟨a, ha⟩, by simpa using hu, adj_iff.mpr ⟨Fin.ne_of_val_ne hne, .inl he⟩⟩

private theorem omissions {i : DominatingSetInstance} (hf : DominatingSetFeasible i) :
    ∃ D, Omitted i D ∧ D.length ≤ 2 * i.2.1.length ∧ ∀ v ∈ D, v < i.1 := by
  obtain ⟨S, hs, hdom⟩ := hf
  have hadj (v) (hv : v ∈ Sᶜ) := (hdom v).resolve_left (Finset.mem_compl.mp hv)
  have hsub : Sᶜ ⊆ active i := fun v hv => by
    obtain ⟨u, -, he⟩ := hadj v hv
    exact (adj_iff.mp he).2.elim (fun h => (ends h).2) fun h => (ends h).1
  have hc := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hc
  refine ⟨Sᶜ.toList.map Fin.val, ⟨?_, ?_, ?_⟩, ?_, by simp⟩
  · exact Sᶜ.nodup_toList.map Fin.val_injective
  · simp only [List.length_map, Finset.length_toList]
    omega
  · simp only [List.forall_mem_map, Finset.mem_toList]
    intro v hv
    obtain ⟨u, hu, he⟩ := hadj v hv
    have hu : u.val ∉ Sᶜ.toList.map Fin.val := by simpa [Fin.val_inj] using hu
    exact (adj_iff.mp he).2.elim (fun h => ⟨_, h, .inr ⟨rfl, hu⟩⟩) fun h => ⟨_, h, .inl ⟨rfl, hu⟩⟩
  · simpa using (Finset.card_le_card hsub).trans (active_card i)

/-! ### Compressing a grid drawing -/

private abbrev grid := SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ

-- Gaps in the list of occupied coordinates can be discarded independently on each axis.
private theorem rank {n : ℕ} (f : Fin n → ℤ) : ∃ g : Fin n → ℕ,
    (∀ v, g v ≤ n) ∧ (∀ u v, g u = g v ↔ f u = f v) ∧ ∀ u v, f u ⋖ f v → g u + 1 = g v := by
  let s := Finset.univ.image f
  let e := (s.orderIsoOfFin rfl).symm
  let x (v : Fin n) : s := ⟨f v, by simp [s]⟩
  have hs : s.card ≤ n := Finset.card_image_le.trans_eq (by simp)
  refine ⟨fun v => (e (x v)).val, fun v => (e (x v)).isLt.le.trans hs, fun u v => ?_,
    fun u v h => ?_⟩
  · simp [Fin.val_inj, x]
  · have h : x u ⋖ x v := h.of_image (OrderEmbedding.subtype (· ∈ s))
    exact Nat.covBy_iff_add_one_eq.mp ((apply_covBy_apply_iff e).mpr h).coe_fin

private theorem drawing {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    (hc : (Graph i).IsContained grid) : ∃ g, Drawing i.2.1 g ∧ g.length ≤ 2 * i.2.1.length ∧
      ∀ r ∈ g, r.1 ≤ i.1 ∧ r.2.1 ≤ i.1 ∧ r.2.2 ≤ i.1 := by
  obtain ⟨f⟩ := hc
  obtain ⟨x, hx, ix, sx⟩ := rank fun v => (f v).1
  obtain ⟨y, hy, iy, sy⟩ := rank fun v => (f v).2
  let row (v : Fin i.1) := (v.val, x v, y v)
  have mem {v : Fin i.1} (h : v ∈ active i) : row v ∈ (active i).toList.map row :=
    List.mem_map_of_mem (Finset.mem_toList.mpr h)
  refine ⟨(active i).toList.map row, ⟨?_, fun e he => ?_⟩, by simpa using active_card i, ?_⟩
  · simp only [List.forall_mem_map, row, Prod.mk.injEq, Fin.val_inj]
    exact fun u _ v _ => by rw [ix, iy, ← Prod.ext_iff]; exact f.injective.eq_iff.symm
  · obtain ⟨h₁, h₂, hn, -⟩ := hw.2 e he
    obtain ⟨hu, hv⟩ := ends (i := i) (u := ⟨e.1, h₁⟩) (v := ⟨e.2, h₂⟩) he
    have h : (Graph i).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := adj_iff.mpr ⟨Fin.ne_of_val_ne hn, .inl he⟩
    exact ⟨_, mem hu, _, mem hv, rfl, rfl, (SimpleGraph.boxProd_adj.mp (f.toHom.map_rel h)).imp
      (fun h => ⟨h.1.imp (sx _ _) (sx _ _), (iy _ _).mpr h.2⟩)
      fun h => ⟨h.1.imp (sy _ _) (sy _ _), (ix _ _).mpr h.2⟩⟩
  · simp only [List.forall_mem_map]
    exact fun v _ => ⟨v.isLt.le, hx v, hy v⟩

private def point (p : ℕ × ℕ) : ℤ × ℤ := (p.1, p.2)

private theorem UnitStep.adj {p q : ℕ × ℕ} (h : UnitStep p q) : grid.Adj (point p) (point q) := by
  have step {x y : ℕ} (h : x + 1 = y) : (x : ℤ) ⋖ y := ⟨by omega, fun _ _ _ => by omega⟩
  exact h.imp (fun h => ⟨h.1.imp step step, congrArg Nat.cast h.2⟩)
    fun h => ⟨h.1.imp step step, congrArg Nat.cast h.2⟩

-- Vertices missing from the table get fresh positions on a negative column.
private theorem Drawing.sound {i : DominatingSetInstance} {g : Table} (hg : Drawing i.2.1 g) :
    (Graph i).IsContained grid := by
  obtain ⟨hg, he⟩ := hg
  have place (v : Fin i.1) : ∃ p : ℤ × ℤ, (∃ r ∈ g, r.1 = v.val ∧ p = point r.2) ∨
      (∀ r ∈ g, r.1 ≠ v.val) ∧ p = (-1, (v.val : ℤ)) := by
    by_cases h : ∃ r ∈ g, r.1 = v.val
    · obtain ⟨r, hr, e⟩ := h
      exact ⟨_, .inl ⟨r, hr, e, rfl⟩⟩
    · exact ⟨_, .inr ⟨fun r hr e => h ⟨r, hr, e⟩, rfl⟩⟩
  choose p hp using place
  have edge (u v : Fin i.1) (h : (u.val, v.val) ∈ i.2.1) : grid.Adj (p u) (p v) := by
    obtain ⟨r, hr, s, hs, er, es, h⟩ := he _ h
    have h₁ : p u = point r.2 := by grind
    have h₂ : p v = point s.2 := by grind
    exact h₁ ▸ h₂ ▸ h.adj
  refine ⟨⟨⟨p, fun {u v} h => ?_⟩, fun u v h => ?_⟩⟩
  · exact (adj_iff.mp h).2.elim (edge u v) fun h => (edge v u h).symm
  · change p u = p v at h
    grind [point]

/-! ### Membership in NP -/

private theorem sound {i : DominatingSetInstance} {c : Cert} (h : Accept (i, c)) :
    WellFormed i ∧ DominatingSetFeasible i :=
  ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.sound⟩, h.2.2.2.1.sound h.1⟩

private theorem complete {i : DominatingSetInstance} (hw : WellFormed i)
    (hf : DominatingSetFeasible i) :
    ∃ c : Cert, Accept (i, c) ∧ (bitEncode c).length ≤ 14 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨D, hD, lD, bD⟩ := omissions hf
  obtain ⟨g, hg, lg, bg⟩ := drawing hw.1 hw.2.2.2
  refine ⟨(D, g), ⟨hw.1, hw.2.1, hw.2.2.1, hD, hg⟩, ?_⟩
  have sD := length_bitEncode_list_le (l := D) (m := i.1.size) fun v hv => by
    simpa using Nat.size_le_size (bD v hv).le
  have sg := length_bitEncode_list_le (l := g) (m := 5 * i.1.size + 2) fun r hr => by
    have h := bg r hr
    have h₁ := Nat.size_le_size h.1
    have h₂ := Nat.size_le_size h.2.1
    have h₃ := Nat.size_le_size h.2.2
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hE := PolyRaw.length_le_encode_list i.2.1
  have hN := length_bitEncode_prod i
  rw [length_bitEncode_prod i.2, BinaryNatEncoding.length_bitEncode] at hN
  have h := Nat.mul_le_mul (show 2 * D.length + 5 * g.length ≤ 14 * (bitEncode i).length by omega)
    (show 2 * i.1.size + 1 ≤ (bitEncode i).length by omega)
  rw [length_bitEncode_prod]
  linarith

/-- **DOMINATING SET on partial grid graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetPartialGrid_mem_NP :
    dominatingSetPartialGridDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_prod cn cp)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_prod dn dp)))
    (P := fun i => WellFormed i ∧ DominatingSetFeasible i) (fun x => ?_) polyAccept
    (fun _ _ h => sound (of_decide_eq_true h)) (14 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · cases h : bitDecode (α := DominatingSetInstance) x <;> simp [dominatingSetPartialGridDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid
