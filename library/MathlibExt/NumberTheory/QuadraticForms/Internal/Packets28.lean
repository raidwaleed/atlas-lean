/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.SharedSchedules
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailPacket
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlocks
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DischargeRules

/-!
# Progressions beyond the initial interval

Each packet checks all branches for a consecutive range of target classes.
Within a row, the residue of the target modulo four is one plus the class index
modulo three.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open LocalBlock Neighbour

private def payload28At0 : ℕ := packWords 312 [
      0x400401001008000010010040000100000400001001008000010000040000100000400401001,
      0x8000010010040000100]

private theorem verified28At0 : ClassData.run dir28 block28 plan28 0 27
    0 18 payload28At0 = true := by decide +kernel

private def payload28At18 : ℕ := packWords 312 [
      0x40080200000c00002001008000030000040080200000c000010020080000300000800402000,
      0xc000020010080000300]

private theorem verified28At18 : ClassData.run dir28 block28 plan28 0 27
    18 18 payload28At18 = true := by decide +kernel

private def payload28At36 : ℕ := packWords 312 [
      0x408000000200020000000c0408000000301020000000400080000003010200000004000800001,
      0x20000040400080000101000200000004000800001010002000004080008000000100020000040c,
      0x2010003000000140c040c00000020100030000040400080000001000]

private theorem verified28At36 : ClassData.run dir28 block28 plan28 0 27
    36 18 payload28At36 = true := by decide +kernel

private def payload28At54 : ℕ := packWords 312 [
      0x40080200000c00002001008000030000040080200000c000010020080000300000800402000,
      0xc000020010080000300]

private theorem verified28At54 : ClassData.run dir28 block28 plan28 0 27
    54 18 payload28At54 = true := by decide +kernel

private def payload28At72 : ℕ := packWords 312 [
      0x400401000008000010010040000200000400001000004000010000040040100000400401001,
      0x4000010010040040200]

private theorem verified28At72 : ClassData.run dir28 block28 plan28 0 27
    72 18 payload28At72 = true := by decide +kernel

private def payload28At90 : ℕ := packWords 312 [
      0x400001000004000010010040040200000400401000004000010000040040200000400001000,
      0x4000010000040040200]

private theorem verified28At90 : ClassData.run dir28 block28 plan28 0 27
    90 18 payload28At90 = true := by decide +kernel

private def payload28At108 : ℕ := packWords 312 [
      0x80800000040002000000040008000010602020000001000080000001000200000418080800000,
      0x200000418080800000040002000000040008000010602020000001000080000002000200000418,
      0x1000080000002000]

private theorem verified28At108 : ClassData.run dir28 block28 plan28 0 27
    108 15 payload28At108 = true := by decide +kernel

private def payload28At123 : ℕ := packWords 312 [
      0x400001000008000010010040000100000400401001008000010000040000100000400001001,
      0x4000010000040040200]

private theorem verified28At123 : ClassData.run dir28 block28 plan28 0 27
    123 18 payload28At123 = true := by decide +kernel

private def payload28At141 : ℕ := packWords 312 [
      0x80040200000c00002001008000030000080040200000c000010020080000300000400802000,
      0xc000010020080000300]

private theorem verified28At141 : ClassData.run dir28 block28 plan28 0 27
    141 18 payload28At141 = true := by decide +kernel

private def payload28At159 : ℕ := packWords 312 [
      0xc0000102000200000004000800001030102000000080008000000301020000000c040800000,
      0x4000800001020002000000040008000010301020000000804000c00000020100030000040804,
      0x200020000000c0408000000301020000000400080000003010200000]

private theorem verified28At159 : ClassData.run dir28 block28 plan28 0 27
    159 18 payload28At159 = true := by decide +kernel

private def payload28At177 : ℕ := packWords 312 [
      0x80040200000c00002001008000030000080040200000c000010020080000300000400802000,
      0xc000010020080000300]

private theorem verified28At177 : ClassData.run dir28 block28 plan28 0 27
    177 18 payload28At177 = true := by decide +kernel

private def payload28At195 : ℕ := packWords 312 [
      0x400001001008000010000040000200000400401000004000010010040040100000400001001,
      0x4000010010040040100]

private theorem verified28At195 : ClassData.run dir28 block28 plan28 0 27
    195 18 payload28At195 = true := by decide +kernel

private def payload28At213 : ℕ := packWords 312 [
      0x80800000040002000000040008000010602020000001000080000002000200000418080800000,
      0x200000418080800000040002000000040008000010602020000001000080000001000200000418,
      0x1000080000002000]

private theorem verified28At213 : ClassData.run dir28 block28 plan28 0 27
    213 15 payload28At213 = true := by decide +kernel

private def payload28At228 : ℕ := packWords 312 [
      0x400001000004000010000040040200000400401000004000010000040040100000400401001,
      0x4000010010040040200]

private theorem verified28At228 : ClassData.run dir28 block28 plan28 0 27
    228 18 payload28At228 = true := by decide +kernel

private def payload28At246 : ℕ := packWords 312 [
      0x80040200000c00001002008000030000040080200000c000010020080000300000800402000,
      0xc000020010080000300]

private theorem verified28At246 : ClassData.run dir28 block28 plan28 0 27
    246 18 payload28At246 = true := by decide +kernel

private def payload28At264 : ℕ := packWords 312 [
      0x104020003000000140c040c00000050301030000000400080000003010200000004000800001,
      0x40008000010200020000000c0408000000301020000000400080000001000200000404000800,
      0x400080000003010200000]

private theorem verified28At264 : ClassData.run dir28 block28 plan28 0 27
    264 15 payload28At264 = true := by decide +kernel

private def payload28At279 : ℕ := packWords 312 [
      0x80040200000c00001002008000030000040080200000c000010020080000300000800402000,
      0xc000020010080000300]

private theorem verified28At279 : ClassData.run dir28 block28 plan28 0 27
    279 18 payload28At279 = true := by decide +kernel

private def payload28At297 : ℕ := packWords 312 [
      0x400401001008000010000040000200000400401000004000010000040040200000400001000,
      0x4000010000040040100]

private theorem verified28At297 : ClassData.run dir28 block28 plan28 0 27
    297 18 payload28At297 = true := by decide +kernel

private def payload28At315 : ℕ := packWords 312 [
      0x80800000040002000000080008000010602020000001000080000001000200000418080800000,
      0x40002000000040008000010602020000001000080000001000200000418]

private theorem verified28At315 : ClassData.run dir28 block28 plan28 0 27
    315 12 payload28At315 = true := by decide +kernel

private def payload28At327 : ℕ := packWords 312 [
      0x40080200000c00002001008000030000080040200000c000020010080000300000400802000,
      0xc000010020080000300]

private theorem verified28At327 : ClassData.run dir28 block28 plan28 0 27
    327 18 payload28At327 = true := by decide +kernel

private def payload28At345 : ℕ := packWords 312 [
      0x4080000002000200000004000800001030102000000080008000000301020000000c040800000,
      0x20000000400080000101000200000004000800001010002000004080008000000100020000040c,
      0x4020003000000140c040c00000050301030000000400080000003010]

private theorem verified28At345 : ClassData.run dir28 block28 plan28 0 27
    345 18 payload28At345 = true := by decide +kernel

private def payload28At363 : ℕ := packWords 312 [
      0x80800000040002000000080008000010602020000001000080000001000200000418080800000,
      0x40002000000080008000010602020000001000080000001000200000418]

private theorem verified28At363 : ClassData.run dir28 block28 plan28 0 27
    363 12 payload28At363 = true := by decide +kernel

theorem packet28 : ClassData.Covers dir28 block28 plan28 0 0 375 :=
  (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified28At0)
    (ClassData.of_run verified28At18))
    (ClassData.Covers.append
    (ClassData.of_run verified28At36)
    (ClassData.Covers.append
    (ClassData.of_run verified28At54)
    (ClassData.of_run verified28At72))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified28At90)
    (ClassData.Covers.append
    (ClassData.of_run verified28At108)
    (ClassData.of_run verified28At123)))
    (ClassData.Covers.append
    (ClassData.of_run verified28At141)
    (ClassData.Covers.append
    (ClassData.of_run verified28At159)
    (ClassData.of_run verified28At177)))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified28At195)
    (ClassData.of_run verified28At213))
    (ClassData.Covers.append
    (ClassData.of_run verified28At228)
    (ClassData.Covers.append
    (ClassData.of_run verified28At246)
    (ClassData.of_run verified28At264))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified28At279)
    (ClassData.Covers.append
    (ClassData.of_run verified28At297)
    (ClassData.of_run verified28At315)))
    (ClassData.Covers.append
    (ClassData.of_run verified28At327)
    (ClassData.Covers.append
    (ClassData.of_run verified28At345)
    (ClassData.of_run verified28At363))))))

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
