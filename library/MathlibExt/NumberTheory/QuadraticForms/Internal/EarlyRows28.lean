/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyCoverage
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DischargeRules

/-!
# Initial representations with dyadic incidence

The packed data give the shared ternary witnesses, the length and position of
each row, and the coordinates and remaining direct witnesses for those rows.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open LocalBlock Neighbour

def early28 : InitialData :=
  ⟨27, 4,
   packWords 312 [
      0x457b73d3b345636494c1],
   packWords 312 [
      0x545002582004104006e0800c80801402002302003c0400640800a01000f0200140400140800001,
      0x201b4040354080680100c60401780802dc080590100a8040146040250180450200800400ec0801,
      0xa582012a140240080458100860201070202040403f40807c0100f30201dc0403a4080720100df0,
      0x806dc100d68201a802030e280608080bc0201730202dc0405a4080b201015f0202b4040554080,
      0x2460204820408f00811902022d02041828081c080fe8201f80203dc080790100ed0201cb060382,
      0x8081728102c9120588040afc0815d0102b004051e280a141013d8202710404d804094048125810,
      0x6ba040d60081a7020344040674080cac1819082031704061a080c0c1017c8202f40205de040ba,
      0xa0203ea0407c0080f58101dd0903b5020732240e50081c781038a020700080dd8101b602036204,
      0x81334102538b049d0408f82811c8102288a044704087a0810cc102090a0408040806040ff8081f,
      0x2810204e11409ae0],
   packWords 312 [
      0xd10040100400842108421084211004010840108200802008018b5d040100802008401082108421,
      0x126307e10842110044d60fc40108020802008041004010080226b07e200840104210842200256b,
      0xf2421084401004010042080200804100402008020080210424e60fc21084402435a82008020080,
      0x200804d5f0c4100408c5d18200809aaec840100802013174010040108401004010096be10424c5,
      0x1011cba0880]⟩

theorem prefix28 : Early.check early28 block28 plan28 0 0 125 = true := by
  decide +kernel

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
