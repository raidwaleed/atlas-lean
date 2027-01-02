# The extension of a homomorphism to Néron models is a homomorphism

Let `M` and `N` be
Néron models over `R` of monoid objects `A` and `B` over `Spec K`, and let `gM`, `gN` be group
object structures on `M.model` and `N.model` for which `M.genericIso` and `N.genericIso` are
homomorphisms (for instance `NeronModel.grpObj`, by `NeronModel.isMonHom_genericIso_grpObj`,
when `A` and `B` are group objects). For every homomorphism `u : A ⟶ B` of monoid objects, its
extension `M.map N u` given by the Néron mapping property is a homomorphism of group objects.
This specializes `NeronModel.isMonHom_of_isMonHom_map`.

Raynaud's statement that the extension `u : 𝒜 → ℬ` of an isogeny `u_K` to Néron models is a
morphism of group schemes (*Hauteurs et isogénies*, §1.1, p. 201) is the special case of abelian
varieties `A`, `B` and an isogeny `u`; here `R` is any domain with fraction field `K`, the Néron
models are locally of finite type (`NeronModel`), and `u` is any homomorphism of monoid objects.
