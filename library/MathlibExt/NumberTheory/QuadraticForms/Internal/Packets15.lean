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

private def payload15At0 : ℕ := packWords 312 [
      0x400002000004004010000040000100000400402000004000010000080000100100400001000,
      0x80000100000400402000004004010010040000100100400001000004004010010040000100,
      0x4000010]

private theorem verified15At0 : ClassData.run dir15 block15 plan15 0 125
    0 30 payload15At0 = true := by decide +kernel

private def payload15At30 : ℕ := packWords 312 [
      0x400002000004004010010040000100000400402000004000010000080000100100400001000,
      0x80000100100400401000004004010000040000100000400402000004004010000040000100,
      0x4000010]

private theorem verified15At30 : ClassData.run dir15 block15 plan15 0 125
    30 30 payload15At30 = true := by decide +kernel

private def payload15At60 : ℕ := packWords 312 [
      0x400002000004004010000040000100100400401000004000010010080000100100400001000,
      0x80000100100400001000004004010010040000100000400402000004000010000080000100,
      0x4000010]

private theorem verified15At60 : ClassData.run dir15 block15 plan15 0 125
    60 30 payload15At60 = true := by decide +kernel

private def payload15At90 : ℕ := packWords 312 [
      0x100400001000004004010000040000100100400401000004000010000080000100100400401000,
      0x40000100000400002000004000010010080000100100400401000004000010010080000100,
      0x4004010]

private theorem verified15At90 : ClassData.run dir15 block15 plan15 0 125
    90 30 payload15At90 = true := by decide +kernel

private def payload15At120 : ℕ := packWords 312 [
      0x400002000004000010010080000100100400401000004004010000040000100000400402000,
      0x10040000100000400402000004004010000040000100000400002000004004010010040000100,
      0x4004010]

private theorem verified15At120 : ClassData.run dir15 block15 plan15 0 125
    120 30 payload15At120 = true := by decide +kernel

private def payload15At150 : ℕ := packWords 312 [
      0x800000010002000004040008000010100020000000c04080000003010200000008000800000,
      0x200000004000800000030102000000040008000010200020000000c04080000003010200000008,
      0x30102000000080008000000100020000040c0408000000100020000000400080000103010,
      0x20100030000041008000c00000020100030000040804000c00001020100030000000c04080,
      0x30102000000040008000010200020000000c040800]

private theorem verified15At150 : ClassData.run dir15 block15 plan15 0 125
    150 30 payload15At150 = true := by decide +kernel

private def payload15At180 : ℕ := packWords 312 [
      0x400402000004004010000040000100000400002000004004010010040000100000400402000,
      0x10040000100000400402000004000010000080000100100400001000004004010010040000100,
      0x4004010]

private theorem verified15At180 : ClassData.run dir15 block15 plan15 0 125
    180 30 payload15At180 = true := by decide +kernel

private def payload15At210 : ℕ := packWords 312 [
      0x800000010002000004040008000010100020000000400080000103010200000004000800000,
      0x2000004080008000000301020000000c0408000000200020000000c04080000001000200000408,
      0x30102000000080008000000100020000040c0408000000100020000000c04080000001000,
      0x8000010100020000040400080000002010003000004140c040c00000020100030000000c04080,
      0x301020000000c040800000040200030000000400]

private theorem verified15At210 : ClassData.run dir15 block15 plan15 0 125
    210 30 payload15At210 = true := by decide +kernel

private def payload15At240 : ℕ := packWords 312 [
      0x8004030000080000100200c00002000008004030000080000100200c0000200000800403000,
      0x200c00002000008004030000080000100200c00002000008004030000080000100200c0000200,
      0x8000010]

private theorem verified15At240 : ClassData.run dir15 block15 plan15 0 125
    240 30 payload15At240 = true := by decide +kernel

private def payload15At270 : ℕ := packWords 312 [
      0x4008030000080000200100c00002000008004030000080000100200c0000200000400803000,
      0x2000008004030000080000100200c00002000008004030000080000100200c0000200]

private theorem verified15At270 : ClassData.run dir15 block15 plan15 0 125
    270 27 payload15At270 = true := by decide +kernel

private def payload15At297 : ℕ := packWords 312 [
      0x8004030000080000100200c00002000004008030000080000200100c0000200000800403000,
      0x200c00002000008004030000080000100200c00002000004008030000080000200100c0000200,
      0x8000010]

private theorem verified15At297 : ClassData.run dir15 block15 plan15 0 125
    297 30 payload15At297 = true := by decide +kernel

private def payload15At327 : ℕ := packWords 312 [
      0x602020000000400080000104000200000018080800000020100030000042010000c00000,
      0x4100008000000602020000000800080000104000200000018080800000020002000004100008,
      0x20002000004100008000000602020000000400080000104000200000018080800000010002000,
      0x80800000020002000004100008000000602020000000400080000104000200000018080800000,
      0x18]

private theorem verified15At327 : ClassData.run dir15 block15 plan15 0 125
    327 27 payload15At327 = true := by decide +kernel

private def payload15At354 : ℕ := packWords 312 [
      0x4008030000080000100200c00002000008004030000080000200100c0000200000400803000,
      0x200c00002000008004030000080000100200c00002000008004030000080000200100c0000200,
      0x8000010]

private theorem verified15At354 : ClassData.run dir15 block15 plan15 0 125
    354 30 payload15At354 = true := by decide +kernel

private def payload15At384 : ℕ := packWords 312 [
      0xc00000060202000000080008000010400020000001808080000001000200000410000800000,
      0x4100008000000602020000000800080000104000200000018080800000020100030000042010,
      0x10002000004100008000000602020000000800080000104000200000018080800000010002000,
      0x80800000010002000004100008000000602020000000800080000104000200000018080800000,
      0x18]

private theorem verified15At384 : ClassData.run dir15 block15 plan15 0 125
    384 27 payload15At384 = true := by decide +kernel

private def payload15At411 : ℕ := packWords 312 [
      0x8004030000080000200100c00002000004008030000080000100200c0000200000800403000,
      0x100c00002000004008030000080000200100c00002000004008030000080000100200c0000200,
      0x8000020]

private theorem verified15At411 : ClassData.run dir15 block15 plan15 0 125
    411 30 payload15At411 = true := by decide +kernel

private def payload15At441 : ℕ := packWords 312 [
      0x8004030000080000200100c00002000004008030000080000100200c0000200000800403000,
      0x2000004008030000080000200100c00002000004008030000080000100200c0000200]

private theorem verified15At441 : ClassData.run dir15 block15 plan15 0 125
    441 27 payload15At441 = true := by decide +kernel

theorem packet15 : ClassData.Covers dir15 block15 plan15 0 0 468 :=
  (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified15At0)
    (ClassData.of_run verified15At30))
    (ClassData.Covers.append
    (ClassData.of_run verified15At60)
    (ClassData.of_run verified15At90)))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified15At120)
    (ClassData.of_run verified15At150))
    (ClassData.Covers.append
    (ClassData.of_run verified15At180)
    (ClassData.of_run verified15At210))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified15At240)
    (ClassData.of_run verified15At270))
    (ClassData.Covers.append
    (ClassData.of_run verified15At297)
    (ClassData.of_run verified15At327)))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified15At354)
    (ClassData.of_run verified15At384))
    (ClassData.Covers.append
    (ClassData.of_run verified15At411)
    (ClassData.of_run verified15At441)))))

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
