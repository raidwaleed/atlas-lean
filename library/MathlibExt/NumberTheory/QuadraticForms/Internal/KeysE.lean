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

def keys22 : Keys :=
  ⟨stage22, ![10, 15, 21], 848,
    packWords 320 [
      0xc2e42dc24c2d42942cc2c427c2b42a425c29c28c22c28427426c26425423c24421423422421c20c2,
      0xadba93abbacbac3ab3aabaa3a4ba43a9ba8ba33a73a7ba5ba6ba13a63a53a3ba2ba23a1ba0baec2b,
      0x832cb25b2c32b324b27b2932132a329b28b22b27324326b26325323b23322321b20b2ebad3ae3a83,
      0xaacaac2a42ab2a7aa32aa2a9aa8aa12a72a5aa4aa6aa62a52a3aa2aa22a1aa0aaeb2bb2d32e32db2,
      0x2c22b227a2922822422a229a28a22a27226a26225223a23221222221a20a2eaad2ae2adaa92abaaa,
      0xc1ab1aa9aa1a99a89a71a29a79a49a59a69a61a11a51a39a21a19a09aea24a2ba2d22e225a2da2ca,
      0x92592492892712312812292692612512392112412212192092e9a81ad1ab9ae1ad9a41a91ac9a31a,
      0xb8bb83b73b5bb13b63b3bb53b23b4bb43b33b1bb0bba92e92b92e12d92d12c92c12792b12912a129,
      0x8437433c36c35c32c34c34433431c3243143ebbe3bcbb93bdbbd3b2bbabbc3b7bbbbbb3ba3b6bb9b,
      0xc05403406c05c04400c03c02c0240140ec3e43543dc39c3d43c43ac3cc3bc37c3b43a439436438c3,
      0x86b85b82b83b81b83380b8238138ec0dc0e401c0d40740cc0bc08c0b40ac09c0a409406408404c07,
      0x5b03302b01b00b0230130eb8db8e38d38c38b389b8cb8bb8ab88b8838a389387b85387386384384b,
      0xa85a82a8228128eb0db0e30d30c30b30ab0830cb0bb09b08b07b0530a303b09307306304b04306b0,
      0x51350b5ea8728da8aa8c287a8e28d28b28428ca8ba83288a89a88284a8a289280a86285283a81a86,
      0x13d235eb5c35d35cb5735db5ab5b35a353b5bb59b58359357b56358b56b55b55353354351b54b52b,
      0x3debdcbdd3db3ddbda3dc3dabd53dbbd7bd9bd93d73d83d23d8bd6bd43d63d5bd3bd33d4bd2bd1bd,
      0x5e45ac5dc5cc5145c45945845b457c5bc5a459c55c57454458c56c56453455453c54c52c52451c5e,
      0xe41dc1cc1941c41141b41441bc1ac15c1a419c17418c17c16c13412c16415414c13c12411c1d45ec,
      0x39db9cb9c39bb9ab92b99b97399398394396b98b97b96395b92393394b93b90b91b9139d41841ec1,
      0x1db1cb19b1b31a316b1bb1ab19317316311b18b17b15b15314312b14b13b11310b1e39a39eb9b39d,
      0x623aa39a3923ba3b23a236a32a32238a38237235a31235233a34a34233231a30a3c31331eb1d3183,
      0x9b61bb9b21bb1ba1b79b91b69b89b81b29b71b59b39b49b41b31b19b11bea3e237a3ca3da3d23c23,
      0x3b13a13213693993793893813713593113393613293493413313193e9be1bd9bd1bc1ba9b51b09b9,
      0xb0b78ba0b28b50b88b80b70b58b38b68b10b48b40b30b18b20be93e13513913d93d13a93c13093b9,
      0x44a445c48447c45443446c44c40c41c44443c42c4144244e8be0bd8bd0b98bc0b60b90bc8ba8bb8b,
      0xc7bc73c5bc63c2bc13c6bc4bc3bc33c1bc0bc23cec4dc4e44c44d44944bc4cc48c4b44ac47449c46,
      0x5b44343b46b44b40b43342b41341b4234ebcdbcd3cbbce3cc3cb3c9bc53ccbcabc8bc93ca3c83c43,
      0xa97a95294293291a92294a93a90a9eb4d347b4e34c34bb4b34cb4ab49b49348b4a34834734634534,
      0xd8ad6ad52d3ad22d4ad2ad0add29ea9c29da9ca9b29a299a9929629ba9aa92a98297296a95a91298,
      0x5ab3ab52b2ab12b4ab42b32b1ab0abd2da2deadcadc2ddad7adb2daad62dbad9ad82d72d5ad12d1a,
      0xb35b32334b34333331b313392beabe2b9abcabdabd2bc2baabbabb2ba2b6ab7ab62b22b8ab82b72b,
      0xcb3eb3e339b3db3d33c33633ab3bb3b33a336b30b39337b35338b32b38337333]⟩

theorem checked22 :
    Folded.check keys22 MarkGrid.grid22 [] 1 = true := by decide +kernel

theorem valid22 : keys22.Valid := Folded.check_sound checked22

def keys23 : Keys :=
  ⟨stage23, ![5, 7, 9], 150,
    packWords 320 [
      0xbb33b1bb2bb23b13b0bb3c33432c32431431c30c31353b52351b52b50b533d3bd1bd23d2bd13d0bd,
      0x13412c11c11410c11a33a33232a32231230a33ab32b1ab2ab22b12b0ab3b33331b32b32331330b33,
      0x3302301301b00b03b81382b83382381b80b83b12311312b11b10b13393b92392b91b91390b92413c,
      0x222a20a21a212239a09a31a29a21a19a11a2453c53452c51c51453a82a83282281281a80a83b02b0,
      0xb21b11b19b3ba0ba33a2ba23a1ba13a3b22323322b20b21b21323aa0aa22a32a2aa1aa12a3a22223,
      0x3b42b42343341340b41b43bc2bc33c13c23c0bc1bc39b31b29]⟩

private def axes23 : List Folded.Axis :=
  [⟨![1, 11, 19], 21, 1⟩]

private theorem checked23 :
    Folded.check keys23 MarkGrid.grid23 axes23 4 = true := by decide +kernel

theorem valid23 : keys23.Valid := Folded.check_sound checked23

end NumberTheory.QuadraticForms.Internal.Keys
