# Residues map through the smallest subfield

Let $p$ be prime and write $\mathbb F_p=\mathbb Z/p\mathbb Z$. Let $K$ be a field with a specified $\mathbb F_p$-algebra structure and let $i:\mathbb F_p\to K$ be its scalar map. Write $k_0$ for the smallest subfield of $K$, $j:k_0\hookrightarrow K$ for inclusion, and $e:k_0\to\mathbb F_p$ for the canonical field isomorphism that identifies $k_0$ with the image of $i$ and sends each element back to its residue in $\mathbb F_p$. For every residue $a\in\mathbb F_p$, $j(e^{-1}(a))=i(a)$.

## Idea

For example, when $p=5$, the residue of $3$ maps directly to $1_K+1_K+1_K$. Taking its prime-subfield representative first gives that same element, now accompanied by the fact that it belongs to $k_0$. The [description of the smallest subfield](../smallest-subfield-of-a-field.md) identifies the subfield; this equality compares the two maps on a specified residue.

## Statements

- [The residue inclusion agrees with the scalar map](the-residue-inclusion-agrees-with-the-scalar-map.md) — `Subfield.coe_botEquivZMod_symm_apply`.

## In Mathlib

- [`Subfield.botEquivZMod`](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/FieldTheory/PrimeField.lean#L76 "Subfield.botEquivZMod") defines the isomorphism from the smallest subfield to the residue field.
