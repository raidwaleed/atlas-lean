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

private def payload33At0 : ℕ := packWords 312 [
      0x100200100000c00005001004000030000100200100000c000040080040000300000800801000,
      0x3004000030000100200100000c00005001004000030000100200100000c000060010040000300,
      0xc000070]

private theorem verified33At0 : ClassData.run dir33 block33 plan33 19 361
    0 30 payload33At0 = true := by decide +kernel

private def payload33At30 : ℕ := packWords 312 [
      0x2028008040000240040400001000004000010000030000100000800100c0000800102000404000,
      0x100000400001000003000024004090010100000c004010000040000100000b00300c0000a00,
      0x20004040]

private theorem verified33At30 : ClassData.run dir33 block33 plan33 19 361
    30 30 payload33At30 = true := by decide +kernel

private def payload33At60 : ℕ := packWords 312 [
      0x100200100000c00006001004000030000100200100000c000040080040000300001400401000,
      0x3004000030000100200100000c00005001004000030000180040100000c000040080040000300,
      0xc000070]

private theorem verified33At60 : ClassData.run dir33 block33 plan33 19 361
    60 30 payload33At60 = true := by decide +kernel

private def payload33At90 : ℕ := packWords 312 [
      0x10000030000100000400000c0000b00302c00c040000100000800100c0000c00401000004000,
      0xc0000800101000004000024004090010100000400003400c03000024004040000100000400,
      0x10000040]

private theorem verified33At90 : ClassData.run dir33 block33 plan33 19 361
    90 30 payload33At90 = true := by decide +kernel

private def payload33At120 : ℕ := packWords 312 [
      0x140040100000c00004008004000030000180040100000c000040080040000300001002001000,
      0x7004000030000100200100000c000060010040000300001c00c0100000c000040080040000300,
      0xc0000e0]

private theorem verified33At120 : ClassData.run dir33 block33 plan33 19 361
    120 30 payload33At120 = true := by decide +kernel

private def payload33At150 : ℕ := packWords 312 [
      0x2400403000020004040000100000400003c01c03000024004090010100000400001000003000,
      0x100c0000c004010000040000100000400000c00008001020004040000100000400000c0000400,
      0x10000080]

private theorem verified33At150 : ClassData.run dir33 block33 plan33 19 361
    150 30 payload33At150 = true := by decide +kernel

private def payload33At180 : ℕ := packWords 312 [
      0x100200100000c000060010040000300001c00c0100000c000040080040000300001002001000,
      0x30000140040100000c00004008004000030000140040100000c000040080040000300]

private theorem verified33At180 : ClassData.run dir33 block33 plan33 19 361
    180 27 payload33At180 = true := by decide +kernel

private def payload33At207 : ℕ := packWords 312 [
      0x1010000040000100000400000c00004000010000030000100000800100c0000b00301000004000,
      0xc0000900102400404000020004040000100000b00302c00c040000100000f00700c0000900,
      0x10000040]

private theorem verified33At207 : ClassData.run dir33 block33 plan33 19 361
    207 30 payload33At207 = true := by decide +kernel

private def payload33At237 : ℕ := packWords 312 [
      0x100200100000c00006001004000030000140040100000c000040080040000300001002001000,
      0x1004000030000440100100000c00010003004000030000100200100000c000040080040000300,
      0xc000050]

private theorem verified33At237 : ClassData.run dir33 block33 plan33 19 361
    237 30 payload33At237 = true := by decide +kernel

private def payload33At267 : ℕ := packWords 312 [
      0x24004030000100000400000c0000800101000004000024004090010100000400001000003000,
      0x100c000040000100000300002c00c0400001000008001020004040000100000a00200c0000400,
      0x10000080]

private theorem verified33At267 : ClassData.run dir33 block33 plan33 19 361
    267 30 payload33At267 = true := by decide +kernel

private def payload33At297 : ℕ := packWords 312 [
      0x100200100000c00005001004000030000100200100000c000040080040000300001800401000,
      0x3004000030000100200100000c00011004004000030000180040100000c000040080040000300,
      0xc000070]

private theorem verified33At297 : ClassData.run dir33 block33 plan33 19 361
    297 30 payload33At297 = true := by decide +kernel

private def payload33At327 : ℕ := packWords 312 [
      0x1010000040000100000c00400c0000400001000003000024004040000100000c00403001004000,
      0x1000009001024004040000100000900100c00008001020004040000100000400000c0000800,
      0x2c00c040]

private theorem verified33At327 : ClassData.run dir33 block33 plan33 19 361
    327 30 payload33At327 = true := by decide +kernel

private def payload33At357 : ℕ := packWords 312 [
      0x100200100000c00004008004000030000140040100000c000040080040000300004401001000,
      0x200000021c8480180100000c00004008004000030000140040100000c000060010040000300,
      0xc000040080040000300]

private theorem verified33At357 : ClassData.run dir33 block33 plan33 19 361
    357 30 payload33At357 = true := by decide +kernel

private def payload33At387 : ℕ := packWords 312 [
      0x301020000000c0408000000200020000000c080400100000103010200000004000800000,
      0x400080000003020100040000040c0408000000100020000000c040800000030102000000080008,
      0x7030201000500000c0c0408000000100020000000c080400100000103020100040000040,
      0x301020000000c08040010000010200020000000c08040010000010302010004000004040008,
      0x301020000000c0408000000200020000000c040800000030201000400000c080008000]

private theorem verified33At387 : ClassData.run dir33 block33 plan33 19 361
    387 30 payload33At387 = true := by decide +kernel

private def payload33At417 : ℕ := packWords 312 [
      0x4030010040000100000800100c0000400001000003000024004040000100000400001000003000,
      0x400c00004000010000030000100000900100c0000900102400404000020004040000100000c00,
      0x10000130]

private theorem verified33At417 : ClassData.run dir33 block33 plan33 19 361
    417 30 payload33At417 = true := by decide +kernel

private def payload33At447 : ℕ := packWords 312 [
      0x10200040400002c00c0400001000004000020004030000100000400000c0000400002400403000,
      0x300c00009001024004040000300100c00401000009001010000040000100000400000c0000800,
      0x100000b0]

private theorem verified33At447 : ClassData.run dir33 block33 plan33 19 361
    447 30 payload33At447 = true := by decide +kernel

private def payload33At477 : ℕ := packWords 312 [
      0x100200100000c00004008004000030000140040100000c000040080040000300001002001000,
      0x3004000030000100200100000c00006001004000030000180040100000c000020020040000300,
      0xc000070]

private theorem verified33At477 : ClassData.run dir33 block33 plan33 19 361
    477 30 payload33At477 = true := by decide +kernel

private def payload33At507 : ℕ := packWords 312 [
      0x2000403000030010040000100000400001000003000020004080010100000400002400403000,
      0x40000100000300002400404000010000040000100000300003c01c0f0070100000400]

private theorem verified33At507 : ClassData.run dir33 block33 plan33 19 361
    507 27 payload33At507 = true := by decide +kernel

private def payload33At534 : ℕ := packWords 312 [
      0x602020000001810080010000010400020000001808080000003010200002010000800000,
      0x602020000000c0408000080400020000003828180810000000705030104000020403020100014,
      0x602020000001810080010000010400020000001808080000003010200002010000800000,
      0x80000006020200000018100800100000104000200000018080800000030102000020100008,
      0x1808080000000200000022626241e1c18161412100e0c0a0806040200118000141]

private theorem verified33At534 : ClassData.run dir33 block33 plan33 19 361
    534 27 payload33At534 = true := by decide +kernel

private def payload33At561 : ℕ := packWords 312 [
      0x100200100000c00004008004000030000180040100000c000110040040000300001002001000,
      0x1004000030000100200100000c00004008004000030000140040100000c000050010040000300,
      0xc000060]

private theorem verified33At561 : ClassData.run dir33 block33 plan33 19 361
    561 30 payload33At561 = true := by decide +kernel

theorem packet33 : ClassData.Covers dir33 block33 plan33 19 0 591 :=
  (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified33At0)
    (ClassData.of_run verified33At30))
    (ClassData.Covers.append
    (ClassData.of_run verified33At60)
    (ClassData.Covers.append
    (ClassData.of_run verified33At90)
    (ClassData.of_run verified33At120))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified33At150)
    (ClassData.of_run verified33At180))
    (ClassData.Covers.append
    (ClassData.of_run verified33At207)
    (ClassData.Covers.append
    (ClassData.of_run verified33At237)
    (ClassData.of_run verified33At267)))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified33At297)
    (ClassData.of_run verified33At327))
    (ClassData.Covers.append
    (ClassData.of_run verified33At357)
    (ClassData.Covers.append
    (ClassData.of_run verified33At387)
    (ClassData.of_run verified33At417))))
    (ClassData.Covers.append
    (ClassData.Covers.append
    (ClassData.of_run verified33At447)
    (ClassData.of_run verified33At477))
    (ClassData.Covers.append
    (ClassData.of_run verified33At507)
    (ClassData.Covers.append
    (ClassData.of_run verified33At534)
    (ClassData.of_run verified33At561))))))

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
