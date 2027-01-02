# Sprague's theorem on sums of distinct squares

Every integer $n > 128$ is a sum of distinct squares of positive integers: there is a finite set $S$ of positive integers with $n = \sum_{s \in S} s^2$. The integer $128$ is not such a sum.

## Expansion

A finite computation with the squares $1^2, \dots, 10^2$ shows that each integer from $129$ to $256$ is a sum of distinct elements of $\{1^2, \dots, 10^2\}$. Suppose that $k \ge 10$ and that each integer from $129$ to $M$ is a sum of distinct elements of $\{1^2, \dots, k^2\}$, where $M \ge 128 + (k + 1)^2$. Then the numbers obtained by adding $(k + 1)^2$ are the integers from $129 + (k + 1)^2$ to $M + (k + 1)^2$, so each integer from $129$ to $M + (k + 1)^2$ is a sum of distinct elements of $\{1^2, \dots, (k + 1)^2\}$. This applies with $k = 10$ and $M = 256$, and then for each larger $k$ in turn. That $128$ is not a sum of distinct squares is a finite check with the squares up to $11^2$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Sprague's article for the largest integer that is not a sum of distinct squares, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Sprague, "Über Zerlegungen in ungleiche Quadratzahlen", *Mathematische Zeitschrift* 51 (1948), 289–290 (not read; unverified).
