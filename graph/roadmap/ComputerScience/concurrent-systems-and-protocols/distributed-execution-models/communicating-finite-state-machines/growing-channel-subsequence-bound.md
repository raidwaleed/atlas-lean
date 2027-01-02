# A subsequence bound for a growing channel word

Let $x,y,z_1,z_2$ be words over a finite alphabet. Write $a\preceq b$ when
$a$ can be obtained from $b$ by deleting letters, not necessarily adjacent,
and write concatenation by juxtaposition. Suppose

$$
z_1\preceq z_2 \qquad\text{and}\qquad xz_2\preceq z_1 y.
$$

Then some cyclic shift of $x$ is a subsequence of $y$: there are words $u,v$
with $x=uv$ and $vu\preceq y$. All words may be empty.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps). Typeset edition: *Information and Computation* 130(1) (1996), 71–90 (not read; unverified). Read the authors' archived revised research report, using its own page numbers: §4.1, pp. 9–10, definitions and Corollary 4.3.
