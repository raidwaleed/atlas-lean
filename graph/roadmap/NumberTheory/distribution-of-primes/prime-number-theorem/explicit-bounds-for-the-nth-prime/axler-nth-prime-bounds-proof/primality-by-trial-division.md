# Testing primality up to the square root

A natural number $q$ is prime if and only if $q\ge 2$ and no integer $d$ with

$$
2\le d\le\lfloor\sqrt q\rfloor
$$

divides $q$. The upper endpoint is included, even when $q$ is a perfect square.

## Sources

- Mathlib, `Nat.prime_def_le_sqrt`, [Defs, line 123](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Prime/Defs.lean#L123 "Nat.prime_def_le_sqrt").
