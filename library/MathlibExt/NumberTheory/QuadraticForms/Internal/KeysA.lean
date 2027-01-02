/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.KeySearch
public import MathlibExt.NumberTheory.QuadraticForms.Internal.OrbitTable

/-!
# Canonical extensions indexed by determinant and folded residues

Each list contains the packed canonical rows. The two checks are separation on
the discriminant grid and membership throughout the box of possible pairings.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Keys

def keys0 : Keys :=
  ⟨stage0, ![5, 5, 5], 53,
    packWords 320 [
      0xb20b23a93291292a92291a90a93b13312b11b12311310b13ab32b2ab22b1ab12b0ab3b32b31b30b3,
      0x3b03302302b01b00b01303a83282a82281a81280a83aa32a2aa22a1aa12a0aa3b22b23322321321]⟩

private def axes0 : List Folded.Axis :=
  [⟨![0, 0, 1], 2, 1⟩, ⟨![0, 1, 0], 2, 2⟩]

private theorem checked0 :
    Folded.check keys0 MarkGrid.grid0 axes0 3 = true := by decide +kernel

theorem valid0 : keys0.Valid := Folded.check_sound checked0

def keys1 : Keys :=
  ⟨stage1, ![7, 7, 10], 151,
    packWords 320 [
      0xb16314b15b15314312b13b13312311b11310b17396b94b95393392b96395b94393b91b92391390b9,
      0x35b35334b32334333b33332b31b31330b37296a96295295a94a91a94293293a92a92291290a97316,
      0x6b86384385384b83381382b82380b872b62b52b42b32b22b12b73b63b53b43b23b33b13b7336b363,
      0xa86285284284a83a83282a81a82281280a87306b06305b05303b04b04303302b01302301b00b0738,
      0x23325324b24323b20b22b22321b213272a62a6aa5aa4aa3aa52a42a32a22a12a2aa1aa0aa7286a85,
      0x73a63a13a6ba4ba5ba3ba53a33a43a23a2ba0ba1ba7326b26325b]⟩

private def axes1 : List Folded.Axis :=
  [⟨![0, 1, 0], 2, 1⟩]

private theorem checked1 :
    Folded.check keys1 MarkGrid.grid1 axes1 2 = true := by decide +kernel

theorem valid1 : keys1.Valid := Folded.check_sound checked1

def keys2 : Keys :=
  ⟨stage2, ![4, 4, 8], 86,
    packWords 320 [
      0x3a1ba13a0ba3281a82a82281280a83302b01b02301300b03382b82381b81380b83402c02401400c0,
      0x314333b2bb23b1bb13b0bb32a22a0aa2aa1aa12a3322322b21b20b21323422422c21c214233a2ba2,
      0x3412c11412411c13392b90b92391b91393312b12311311b10b132b1ab22b0ab12b33323313334324,
      0x3292a91292290a91a9]⟩

private def axes2 : List Folded.Axis :=
  [⟨![0, 1, 0], 2, 1⟩, ⟨![1, 0, 0], 2, 2⟩]

private theorem checked2 :
    Folded.check keys2 MarkGrid.grid2 axes2 3 = true := by decide +kernel

theorem valid2 : keys2.Valid := Folded.check_sound checked2

def keys3 : Keys :=
  ⟨stage3, ![4, 4, 4], 24,
    packWords 320 [
      0x3332b30b32331b31333292a91292291a90a93281a82a82281280a83322b22321b21320b2]⟩

private theorem checked3 :
    Folded.check keys3 MarkGrid.grid3 [] 1 = true := by decide +kernel

theorem valid3 : keys3.Valid := Folded.check_sound checked3

def keys4 : Keys :=
  ⟨stage4, ![9, 9, 12], 167,
    packWords 320 [
      0xab32b3ab22b1ab0abab3a338339b39338b35336332337b37336b35b33334b34333b32b31331b30b3,
      0x16315315b14b14311b13312312b11310b1a2baab92b9ab82b8ab5ab12b72b7ab62b6ab52b2ab42b4,
      0x6298a99295291a97a96a97295a92293294a91293a94292a90a9ab1a318b13b19b19316b18317b173,
      0x301300b0ab2a329b29327328b28327b26b23b24b26325b25324323321322b22321b20b2aa9a299a9,
      0x86285285a84282a81a82280a8ab0930a309b07b08b08307306b05306305b03304b03b04301b02b02,
      0x8aa72a7aa5aa62a4aa52a3aa32a0aa22a2aa12a1aaaa87283a8a289289a81288a87a88286a83284a,
      0xaaa6aa9aaa2a92a42a82a]⟩

private theorem checked4 :
    Folded.check keys4 MarkGrid.grid4 [] 1 = true := by decide +kernel

theorem valid4 : keys4.Valid := Folded.check_sound checked4

def keys5 : Keys :=
  ⟨stage5, ![9, 9, 16], 258,
    packWords 320 [
      0xb12313311310b1b39ab9739939a399b98b92398395b97b94396b96395392b94b93b93391b91390b9,
      0x92295a96295293a94a92a93291290a9b31ab12b16b1a319319b15b18317317b16311b13b15314314,
      0x1bba3b9bb93b5bb83b7bb73b63b3bb2bb53b4bb43b33b23b13bb29aa9929a298a99a94298296a97a,
      0x2b12bab3b338b39b3a339333b37b36338337335b31b34b33335334332b32330b31338bbb3babb6bb,
      0x23b21b22b21323322320b2b2b9ab7ab5aba2b8ab92b0ab82b6ab62b72b4ab2ab52b3ab32b42b1ab2,
      0x73a43a6ba63a5ba4ba3ba0ba33a2ba23a13ab32a32ab29b27b28b27329328325326324b26b25b243,
      0x388b87b87385b83b86b84386385384b82383380b82b81b8138b3aabaa3a9ba7ba1ba93a8ba83a53a,
      0xab09b0a307b09308308b07300b05304306b05b06303b04b01b03302302b0130b389b8ab8838a389,
      0x32a1aa12a22ab285a89a8aa8a288289283a87a88a87286a85286284284a82283281a82a80a8128b3,
      0xb2aa2aaaa8aa9aa2aa92a42a7aa72a82a62a6aa52a4aa5aa3aa0aa]⟩

theorem checked5 :
    Folded.check keys5 MarkGrid.grid5 [] 1 = true := by decide +kernel

theorem valid5 : keys5.Valid := Folded.check_sound checked5

def keys6 : Keys :=
  ⟨stage6, ![7, 7, 7], 39,
    packWords 320 [
      0xa86285a85284284a83283a82a81a82281280a87296a96295a95294a94293a93292a92291a91290a9,
      0x72b6ab62b52b4ab42b32b2ab22b0ab12b7286]⟩

private theorem checked6 :
    Folded.check keys6 MarkGrid.grid6 [] 1 = true := by decide +kernel

theorem valid6 : keys6.Valid := Folded.check_sound checked6

def keys7 : Keys :=
  ⟨stage7, ![4, 4, 8], 62,
    packWords 320 [
      0xb11312311b10b13281a82a82281280a83302b02301300b03382b82381b81380b83332b32331330b3,
      0x31232ab32b1ab22b12b0ab32a22a2aa1aa0aa12a3322320b22b21b21323390b92b92391b91393312,
      0x3292a91290a92291a93231a322]⟩

private def axes7 : List Folded.Axis :=
  [⟨![1, 11, 2], 20, 1⟩]

private theorem checked7 :
    Folded.check keys7 MarkGrid.grid7 axes7 3 = true := by decide +kernel

theorem valid7 : keys7.Valid := Folded.check_sound checked7

def keys8 : Keys :=
  ⟨stage8, ![5, 7, 7], 124,
    packWords 320 [
      0x2b0ab3b33332b32331b31330b33bb1bb33b2bb23b13b0bb3ad2ad1ad0ad3b53351b52b52351350b5,
      0x92a91a90a93b13312b12311b11310b13b92b91b90b93a33232a31a32231230a33ab32b2ab1ab22b1,
      0x2b22321b21320b23a82a83282281281a80a83b03302b02301b01300b03b82b83381382381b80b83a,
      0x2c12c1ac0ac3aa32a22a2aa1aa0aa12a3a23222222a21a20a21223ba23a33a2ba0ba1ba13a3b2332,
      0x3bd1bd2bd3bc33c13c1bc3b42343342b40b41b41343ac2ac32c2]⟩

private def axes8 : List Folded.Axis :=
  [⟨![0, 0, 1], 4, 1⟩, ⟨![0, 1, 1], 4, 1⟩]

private theorem checked8 :
    Folded.check keys8 MarkGrid.grid8 axes8 4 = true := by decide +kernel

theorem valid8 : keys8.Valid := Folded.check_sound checked8

end NumberTheory.QuadraticForms.Internal.Keys
