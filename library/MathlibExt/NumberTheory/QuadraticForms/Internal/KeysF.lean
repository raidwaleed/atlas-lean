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

def keys24 : Keys :=
  ⟨stage24, ![10, 15, 24], 1062,
    packWords 320 [
      0xcae4adcad4a94accac4a5ca7cab4aa4a4ca9ca8ca2ca84a74a6ca14a64a54a3ca44a34a24a1ca0ca,
      0x2e42dc2942bc2cc2c42b42142ac25c2a423429c28c27427c24c26c26425423c22c22421c20c2ecab,
      0xdba43acba4bac3ab3a7ba83a93aa3a9ba8ba2ba73a6ba63a53a3ba33a13a23a1ba0baec2842d4244,
      0xb2ab24b2cb2432c32b327b2a321329b28b27325b26b26325323b22b22321b20b2eba5babbad3ae3a,
      0xac2ab2a7aa92a82a32aa2a9aa8aa72a2aa42a6aa62a52a3aa12a22a1aa0aaeb2d32332e32db2932b,
      0xc22422322b227a2a229a28a27225a24a26a26225223a22a22221a20a25aaeaad2abaae2adaa4aaca,
      0x1a79a81aa1a99a89a29a71a41a69a61a51a39a31a11a21a19a09aea2d22e22da2122922aa2ba2ca2,
      0x2a12992892712112292492792592692612512392212192092e9ab9a49ad1ae1ad9a91a59ac9ac1ab,
      0x8437435c33c31436432c35432434c34433431c30c3e92d12b92812e12d92312912c92c12b12a9241,
      0xcb84b74b3cb6cb5cb2cb4cb44b34b1cb24b14bec3e43cc3dc37c3d43ac3c43bc3b43a436c39c38c3,
      0x87c85483480c86c85c84483c82c8248148ecbe4b9cb7cbdcbd4bc4bacbccbbcbb4b54ba4b94b64b8,
      0x1c04c06c05c02c03c03400c0240140ec8dc8e48d481c8cc8bc88c8b48748ac89c8a484c894864884,
      0xb85b83380b82b81b8238138ec0dc0e40d40c40b408409c0540cc0bc08c0ac0a409407c0440740640,
      0x5b02b01b0230130eb8db8b38e38d38c38ab8cb8bb88387b89b88b8a389386387385384b83b84386,
      0xa8228128eb0db0c30e30d30ab0b307b0330cb0bb09b08b08307304b0a309306305304303b00b06b,
      0xbdea8da8c28728e28d28528b28aa89a8828ca8ba83a88a87a8428a289286284a83286a85a82a81a8,
      0xdebdd3dcbdabddbdb3d83da3dbbd9bd73d93d7bd63d1bd8bd6bd3bd5bd53d33d23d43d4bd2bd13d0,
      0xec5cc5d45a45dc5c457c5ac5445745bc59c59455458453c52458c56c56455c53454c52c51c5145c3,
      0xcde4d94ddcdccdc4d84db4d7cdbcda4d9cd5cd74d34d8cd6cd64d14d54d3cd4cd2cd24d1cde45b45,
      0xad8ad0ac8ac0a78ab0a90aa0a98a48a88a70a28a80a30a68a60a10a50a38a40a20a18aacdd4d44de,
      0x949dc9cc9849c49b49349bc9ac9a495c99c94497492c98c97c96c96495494c93c92491c9e8ab8ae0,
      0x41541dc1cc1c41741bc1ac19c19418416c18c17c16412c12415c13414c13c10c11c1141d49ec9e49,
      0x9db9cb99b9b39a39bb9ab99396b96398b97b95b93395394391b92b94b93b91390b9e41b41ec1a41d,
      0xd1bc1ba9b99b91bb9bb1ba1b61b69b89b81b71b59b11b39b51b29b49b41b31b19b09bc39eb9d3983,
      0x13993513b93b13a1369391329389381309371359321339349341331319311379be9be1bc9bd9b21b,
      0xbb0ba0b68b98b50b78b20b88b80b70b58b38b10b28b60b48b40b30b18be93e13793d93d13c13a936,
      0x603c83a83b83b03a03883803283703583383683103483403303183203e8be0b90bd8bd0ba8bc0bb8,
      0x4cacc74c9cc64ca4c84c7cc54c1cc34c6cc4cc44c3cc2cc14c24ce83503983e03903d83d03783c03,
      0x45c4a448444445447c47446442c46c44c41443c43440c4244eccdcc8cce4cc4cd4c94cbcc5cccccb,
      0x3bca3c83c73c53c5bc43c6bc4bc0bc33c2bc13c1bc23cec4dc4d44e441c4c448c4b449c4cc4ac494,
      0x344346345b45343b43346b44b42b41b40b4134234ebc63cd3cb3ce3cc3cbbc93c7bccbcabc9bc8bc,
      0x18317314315b11318b17b15313312314b13b10b1eb4734e34c34bb4b34cb4ab49b49348b47b4a348,
      0x7355b58b56b54355353b52351354b52b50b5d31a31eb1c31db1cb1b319319b1631bb1ab11b12b16b,
      0xb38337335b35333b31334b34333331b30b3d35935eb5cb5c35db5a35b35ab51b5bb59b57b5835635,
      0xb83b73b3bb5bb4bb43b33b1bb13beb3e33cb3933db3d33c332b3ab36339b3bb3b33a332336b37b38,
      0x3292a91291a94a93a90a9cbbebbe3b9bb23bdbbd3bc3b63babb7bb2bbbbbb3ba3b93b6bb53b0bb8b,
      0xa31232a34a34233231a3229ea9c29b29da9ca99a9a299295a9ba9aa98297296a96295298a97a9429,
      0xb4ab42b32b1abca3ea3e239a3523da3d23c230a3aa3923ba3b23a237a36a36232238a38237235a33,
      0x1ad4ad2adcabeab52be2bdabd2bc2b62baab9abbab2abb2ba2b6ab7ab8ab82b72b5ab12b3ab22b0a,
      0xb2d22deadcadc2d72ddad3adaada2d92dbad9ad5ad82d7ad52d0ad8ad6ad42d32d]⟩

theorem checked24 :
    Folded.check keys24 MarkGrid.grid24 [] 1 = true := by decide +kernel

theorem valid24 : keys24.Valid := Folded.check_sound checked24

end NumberTheory.QuadraticForms.Internal.Keys
