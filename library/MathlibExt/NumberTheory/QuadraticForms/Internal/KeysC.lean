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

def keys13 : Keys :=
  ⟨stage13, ![11, 15, 22], 963,
    packWords 320 [
      0xbdd3dc3d93d63dbbdcbdb3da3dabd53d8bd9bd83d6bd73d7bd23d13d4bd5bd43d2bd33d3bd1bd0bd,
      0x58b5b35cb5a35935ab58359b57351b56356b57b55354b54355b53352352b53b51350b5fbde3ddbde,
      0xcc3c43b437437c39c36439438433431c36c34c35c32435434432c31430c3e35fb5db5d35eb5c35bb,
      0xbbb3b1bb8bb9bb33b93b7bb83b6bb23b4bb5bb53b3bb43b2bb0bbfc3f43ac3ec3e433c3d43bc3a43,
      0x39b39337338336b34b32335b35333334331332b30b3fbbf3bdbbebbe3bd3b13b73bbbbcbb63bc3ba,
      0x82b6ab4ab22b5ab3ab52b42b1ab2ab0abfb38b3f33ab31b3eb3e33d33bb3633cb3c333b3a33b337b,
      0xa33235a35234232232a30a3fabdabf2beab62be2bd2bbab72bcabaabc2bb2b32b8ab9ab7ab12b92b,
      0xb19b41b29b09bfa3f238a3aa3ea3e23d23ba3a23ca33a3c23b237a31237239a39231a38236236a34,
      0xa1bf9bf1be9bd9be1ba9bd1b31b61b71bc9bb9bc1bb1b79b99b89b91b39b81b69b11b21b59b49b51,
      0xc1e41dc1841b416c1cc1c41bc1ac17419c19418c17c12c13416414411415c15414c13c12411c10c1,
      0x9ab9cb9939b39bb9a399b96b96398398b97395393b95b92b92394394b93391391b90b9fc1f41a41e,
      0xab1bb16319b18317317b18b16b15312315b14313313b14b12b11311b10b1fb9e397b9eb9d39db9c3,
      0xa9a29ba99299a97a97298a96292a95a93a93294a92291a90a9fb1e31eb1d31c31db1931cb1b31a31,
      0x2a92692992892812392412792712612512492112312292192092fa9d29ea96a9c29da9b29529ca9a,
      0x84c54c44c7cc74c3cc64c5cc4cc34c2cc1cc14cf92e12b92f12e92c92592a12d92212d12912c12b1,
      0x447c46c45c44441c42c4344244144fcce4ccccf4cecc6cc24ca4cdccd4cc4cbcc8ccb4cacc9cc94c,
      0xc23c33c1bc0bc13cfc4c44ec4f44e449c48c43c4d44dc4cc4bc4644844ac4b44a449445440c44c47,
      0x134ebcfbce3cf3cd3ccbcdbcc3cabcbbca3cb3c9bc83c43c8bc93c73c2bc6bc7bc63c4bc53c5bc3b,
      0xb4f34cb4d34c34db4a34ab4bb47349b4b348b48349346b42346347b45344344b45b42b41b43340b4,
      0x8ab8c38cb89385b8b388381389b8a388b87382b87b84b84386386b85383b83381b82380b8e34fb43,
      0x9c0840540b40ac0a409406404c07c07406c05c00c04403c03402c0240140fb8eb8d38f38bb8e38db,
      0xca5ca54a44a84a14a7ca74a6ca64a4ca3ca34a2ca24a1cafc0c40f40ec01c0e40dc0d40cc0bc08c0,
      0x23c20c27c24427426421422424c23422c21c2fcabcaf4aecae4adca94ad4accac4a8cab4aacaa4a9,
      0x5ba63a4ba23a33a2ba13a1bafc2e42cc2f42bc2ec2542dc2a42d42c429428c2b42ac29c25c28426c,
      0x322b20b21b2fbae3af3aebacba43adbad3abbac3a8baa3ab3a53aaba93a9ba83a3ba0ba6ba7ba73a,
      0xafb2e32f32eb2cb2a32db2d32c32932b32432ab28b29b26b21328325b23b27b27325326324b22323,
      0x6aaeaaa2adaabaad2ac2a42a8aab2a92aaaa22a9aa82a52a0aa7aa5aa72a62a3aa4aa32a12a2aa1a,
      0x226a25a2c22a228a2b22222aa29a28223a25227a27226224224a21220a23222a21a2faae2acaaf2a,
      0xa11aa1aa9a51a99a81a41a79a69a71a39a61a49a09a31a21a29a19afa2e22922ca2f22ea2ba2da2d,
      0x8307307b06305305b06b04b03b03301b00b0130230f9ab9af1ae1ae9a91ad9ac9ad1ac1a89a59ab1,
      0xa85286a84282a83a83281280a8228fb0eb0f30d30e30db0c30bb0cb0ab02b0b309b08b0430930a30,
      0xb54b4cb44b2cb1cbfa8ea8c28aa8f28d28e28828da8ba8ca89a84a8b289288a8a286287281a87a85,
      0x1453c5245fcbf4becba4be4bdcbd4bacb34bccbc4bbcbb4b74b7cb9cb94b8cb84b3cb6cb24b5cb14,
      0xcd2cdf45fc5e45ec5dc5a45b45c45cc5bc5845ac57456c59459c58c57c56454451c52c55455c54c5,
      0xdf4ddcdecde4dd4dbcd74dccdc4d8cdb4dacd64d9cd94d84d7cd6cd34d14d4cd24d5cd54d1cd44d3,
      0xe93e13893d13b93c93193c13b13a13793613993913393813713693493213593513113413313293fc,
      0xf93f13a93]⟩

theorem checked13 :
    Folded.check keys13 MarkGrid.grid13 [] 1 = true := by decide +kernel

theorem valid13 : keys13.Valid := Folded.check_sound checked13

end NumberTheory.QuadraticForms.Internal.Keys
