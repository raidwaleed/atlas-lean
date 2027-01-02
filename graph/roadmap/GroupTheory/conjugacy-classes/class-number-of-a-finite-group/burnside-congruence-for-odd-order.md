# Burnside's congruence for the class number of a group of odd order

Let $G$ be a finite group of odd order and let $k$ be the number of its [conjugacy classes](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md). Then

$$|G| \equiv k \pmod{16}.$$

## Expansion

Suppose that $g \in G$ is conjugate to $g^{-1}$, so that $hgh^{-1} = g^{-1}$ for some $h \in G$. Then $h^2$ commutes with $g$. Since $h$ has odd order, it is a power of $h^2$, so $h$ commutes with $g$ and $g = g^{-1}$. Since $g$ has odd order, $g = 1$. So the class of $1$ is the only class that is closed under inversion, and by the equality of the numbers of real classes and of real-valued irreducible characters the trivial character is the only irreducible character that is real-valued. The other irreducible characters form $(k - 1)/2$ pairs of complex conjugate characters of equal degree. The degrees $d$ are odd, because they divide $|G|$, so $d^2 \equiv 1 \pmod 8$, and each pair contributes $2d^2 \equiv 2 \pmod{16}$ to the sum of the squares of all degrees, which is $|G|$. So $|G| \equiv 1 + (k - 1) \pmod{16}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Burnside's book for the congruence modulo 16 for groups of odd order, compare the statement with it and give the place.

## Depends on

- [Group](../../group-basics/group.md)
- [Conjugacy class](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md)

## Proof depends on

- [Real conjugacy classes and real-valued irreducible characters of a finite group](../../characters-of-finite-groups/irreducible-characters-and-class-functions/real-classes-and-real-characters.md)
- [Number of irreducible characters](../../characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md)
- [Degrees of irreducible representations divide the group order](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/degree-dvd-card.md)
- [Sum of squared degrees](../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/sum-deg-sq.md)
- [Character of the dual representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-dual-eq-conj.md)

## Sources

- W. Burnside, *Theory of Groups of Finite Order*, second edition, Cambridge University Press, 1911 (not read; unverified).
