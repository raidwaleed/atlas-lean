/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PagedAddressTranslation

/-!
# Consistency of translation lookaside buffers under shootdown

Multi-core paged address translation: one page table per address-space identifier and one
tagged TLB per core. Translation steps reuse `translate` on the running address space's
slice; shootdown steps change one entry and invalidate that `(asid, vpn)` pair on every
core atomically; context-switch steps retarget a core, either flushing its TLB or keeping
tagged entries used only for the running identifier.

`Cslib.Semantics.PagedAddressTranslation.Asid` is the address-space identifier type and
`Cslib.Semantics.PagedAddressTranslation.Tlb` the per-core tagged cache from identifier
and page pairs to mappings. `Cslib.Semantics.PagedAddressTranslation.System` holds the
per-identifier tables, the per-core TLBs and the running identifier of each core, with
`Cslib.Semantics.PagedAddressTranslation.System.slice` selecting one core's entries for its
running identifier, `Cslib.Semantics.PagedAddressTranslation.System.Agrees` stating that
every cached entry equals its page's table mapping with a valid and present entry, and
`Cslib.Semantics.PagedAddressTranslation.System.translateCore` running one translation step
on a core. `Cslib.Semantics.PagedAddressTranslation.Shootdown` changes one page entry of
one identifier while removing that pair from every TLB; similarly
`Cslib.Semantics.PagedAddressTranslation.ContextSwitch` retargets one core, flushing or
keeping its TLB. `Cslib.Semantics.PagedAddressTranslation.Step` is one of the three steps
and `Cslib.Semantics.PagedAddressTranslation.Reachable` iterates them from empty TLBs. The
proof shows agreement by induction on reachability, using
`Cslib.Semantics.PagedAddressTranslation.translate_spec` for translation steps, injectivity
of linear-table entry addresses for shootdown steps and a flush-or-keep split for
context-switch steps, then derives the translate-equals-walk equation from agreement.

## Main results

* `Cslib.Semantics.PagedAddressTranslation.tlb_shootdown_consistency`: in every state
  reachable from empty TLBs, every TLB entry agrees with its identifier's page table, so
  translating through a core's running slice equals mapping the table walk to addresses.

## References

* R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*,
  version 1.10, Arpaci-Dusseau Books, chapter 19 "Paging: Faster Translations (TLBs)",
  `https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf`: the TLB as a cache of
  virtual-to-physical translations with valid and protection bits, TLB miss handling by
  walking the page table, and Section 19.5 (context switches: flushing the TLB when the
  page-table base register changes, or address space identifiers, with the example of
  virtual page 10 mapped to frames 100 and 170). The book does not state the shootdown
  discipline or the invariant.
* D. L. Black, R. F. Rashid, D. B. Golub, C. R. Hill and R. V. Baron, "Translation
  lookaside buffer consistency: a software approach", *Proceedings of the Third
  International Conference on Architectural Support for Programming Languages and Operating
  Systems (ASPLOS III)*, ACM, 1989, pp. 113–122,
  `https://doi.org/10.1145/70082.68193`: Section 3 (the TLB consistency problem) and
  Section 4 (the shootdown solution).
-/

@[expose] public section

namespace Cslib.Semantics.PagedAddressTranslation

abbrev Asid := Nat

abbrev Tlb := Asid × Nat → Option Mapping

structure System (nCores : Nat) where
  tables : Asid → PageTable
  tlbs : Fin nCores → Tlb
  running : Fin nCores → Asid

def System.slice {nCores : Nat} (s : System nCores) (c : Fin nCores) : Cache :=
  fun page => s.tlbs c (s.running c, page)

def System.Agrees {nCores : Nat} (s : System nCores) : Prop :=
  ∀ (c : Fin nCores) (asid : Asid),
    Cache.AgreesWith (fun page => s.tlbs c (asid, page)) (s.tables asid)

def System.translateCore {nCores : Nat} (s : System nCores) (c : Fin nCores)
    (bits : Nat) (access : Access) (address : Nat) : System nCores :=
  let asid := s.running c
  let next := (translate (s.tables asid) (s.slice c) bits access address).2
  let tlb : Tlb := fun key => if key.1 = asid then next key.2 else s.tlbs c key
  { s with tlbs := Function.update s.tlbs c tlb }

def Shootdown {nCores : Nat} (s s' : System nCores) (asid : Asid) (page : Nat) : Prop :=
  (∀ a, a ≠ asid → s'.tables a = s.tables a) ∧
  (s'.tables asid).base = (s.tables asid).base ∧
  (s'.tables asid).entryBytes = (s.tables asid).entryBytes ∧
  (∀ addr, addr ≠ (s.tables asid).entryAddress page →
    (s'.tables asid).entryAt addr = (s.tables asid).entryAt addr) ∧
  (∀ c key, key ≠ (asid, page) → s'.tlbs c key = s.tlbs c key) ∧
  (∀ c, s'.tlbs c (asid, page) = none) ∧
  s'.running = s.running

def ContextSwitch {nCores : Nat} (s s' : System nCores) (c : Fin nCores)
    (asid : Asid) : Prop :=
  s'.tables = s.tables ∧
  s'.running = Function.update s.running c asid ∧
  (∀ c', c' ≠ c → s'.tlbs c' = s.tlbs c') ∧
  (s'.tlbs c = (fun _ => none) ∨ s'.tlbs c = s.tlbs c)

inductive Step {nCores : Nat} (bits : Nat) : System nCores → System nCores → Prop where
  | translateStep (c : Fin nCores) (access : Access) (address : Nat) (s : System nCores) :
      Step bits s (s.translateCore c bits access address)
  | shootdownStep (s s' : System nCores) (asid : Asid) (page : Nat) :
      Shootdown s s' asid page → Step bits s s'
  | switchStep (s s' : System nCores) (c : Fin nCores) (asid : Asid) :
      ContextSwitch s s' c asid → Step bits s s'

inductive Reachable {nCores : Nat} (bits : Nat) : System nCores → Prop where
  | initial (s : System nCores) : (∀ c, s.tlbs c = fun _ => none) → Reachable bits s
  | step (s s' : System nCores) : Reachable bits s → Step bits s s' → Reachable bits s'

private theorem entryAddress_injective (table : PageTable) {p1 p2 : Nat}
    (h : table.entryAddress p1 = table.entryAddress p2) : p1 = p2 := by
  unfold PageTable.entryAddress at h
  have hmul : p1 * table.entryBytes = p2 * table.entryBytes :=
    Nat.add_left_cancel h
  exact Nat.mul_right_cancel table.entryBytes_pos hmul

private theorem translate_fst_eq (table : PageTable) (cache : Cache) (bits : Nat)
    (access : Access) (address : Nat) (hcache : cache.AgreesWith table) :
    (translate table cache bits access address).1 =
      Except.map (fun m : Mapping => m.frame * pageSize bits + offset bits address)
        (walk table access (vpn bits address)) := by
  have hmatch := (translate_spec table cache bits access address hcache).2.2.2
  cases hwalk : walk table access (vpn bits address) <;> rw [hwalk] at hmatch
  · exact congrArg Prod.fst hmatch
  · exact congrArg Prod.fst hmatch.1

private theorem reachable_agrees {nCores bits : Nat} {s : System nCores}
    (hreach : Reachable bits s) : s.Agrees := by
  induction hreach with
  | initial s hempty =>
    intro c asid page mapping hfound
    simp [hempty] at hfound
  | @step s s' _ hstep ih =>
    cases hstep with
    | @translateStep c access address _ =>
      have hnext := (translate_spec (s.tables (s.running c)) (s.slice c) bits access address
        (ih c (s.running c))).2.2.1
      intro c' asid' page' mapping' hfound
      simp only [System.translateCore] at hfound ⊢
      by_cases hc : c' = c
      · subst c'
        rw [Function.update_self] at hfound
        by_cases ha : asid' = s.running c
        · subst asid'
          exact hnext (by simpa using hfound)
        · exact ih c asid' (by simpa [ha] using hfound)
      · exact ih c' asid' (by simpa [Function.update_of_ne hc] using hfound)
    | @shootdownStep _ _ asid page hshoot =>
      obtain ⟨htab_ne, hbase, hbytes, hentry, htlb_ne, htlb_eq, -⟩ := hshoot
      intro c' asid' page' mapping' hfound
      dsimp only at hfound
      by_cases hkey : (asid', page') = (asid, page)
      · rw [hkey, htlb_eq] at hfound
        contradiction
      rw [htlb_ne _ _ hkey] at hfound
      have hold := ih c' asid' hfound
      by_cases ha : asid' = asid
      · subst asid'
        have hne : (s.tables asid).entryAddress page' ≠ (s.tables asid).entryAddress page :=
          fun heq => hkey (by rw [entryAddress_injective _ heq])
        have heq : (s'.tables asid).lookup page' = (s.tables asid).lookup page' := by
          unfold PageTable.lookup PageTable.entryAddress
          rw [hbase, hbytes]
          exact hentry _ hne
        rwa [heq]
      · rwa [htab_ne _ ha]
    | @switchStep _ _ c _ hswitch =>
      obtain ⟨htab, -, htlb_ne, hflush⟩ := hswitch
      intro c' asid'
      rw [htab]
      by_cases hc : c' = c
      · subst c'
        rcases hflush with h | h
        · intro page mapping hfound
          simp [h] at hfound
        · simpa only [h] using ih c asid'
      · simpa only [htlb_ne _ hc] using ih c' asid'

/-- **Consistency of translation lookaside buffers under shootdown.** On a machine with
`nCores` cores, `bits` offset bits, one page table per address-space identifier and one TLB
per core whose entries are tagged by identifier and page, consider the states reachable from
a state with empty TLBs by three kinds of step: a translation step, in which one core runs
`translate` on its running identifier's table and its entries tagged with that identifier,
which then hold the cache `translate` returns; a shootdown step, in which the entry of one
page in one identifier's table may change and, in the same step, the entry tagged with that
identifier and page is removed from every core's TLB, nothing else changing; and a
context-switch step, in which one core switches to an identifier and either flushes its TLB
or keeps it, nothing else changing. Every such state satisfies `Agrees`: every cached entry
on every core equals the mapping of its page's entry in the table of its identifier, and
that entry is valid and present. Hence, on every core, `translate` through the entries
tagged with the running identifier returns `Except.map` of `walk` on that identifier's
table, with the translated address.

Source: R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy
Pieces*, v1.10, Chapter 19, `https://pages.cs.wisc.edu/~remzi/OSTEP/vm-tlbs.pdf` (the TLB as
a cache of translations, miss handling, and §19.5 context switches). The source does not
state the shootdown discipline or the invariant. -/
public theorem tlb_shootdown_consistency {nCores bits : Nat} {s : System nCores}
    (hreach : Reachable bits s) :
    s.Agrees ∧
      ∀ (c : Fin nCores) (access : Access) (address : Nat),
        (translate (s.tables (s.running c)) (s.slice c) bits access address).1 =
          Except.map (fun m : Mapping => m.frame * pageSize bits + offset bits address)
            (walk (s.tables (s.running c)) access (vpn bits address))
    := by
  have hag := reachable_agrees hreach
  refine ⟨hag, fun c access address => translate_fst_eq _ _ _ _ _ (hag c (s.running c))⟩

end Cslib.Semantics.PagedAddressTranslation
