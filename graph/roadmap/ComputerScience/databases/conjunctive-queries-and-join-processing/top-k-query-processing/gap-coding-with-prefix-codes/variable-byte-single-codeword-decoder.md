# Variable-byte decoding of one codeword

For a finite list $w$ of bytes (integers from $0$ to $255$),
$\mathrm{vbDecodeOne}(w)$ reads one natural number from the front and returns it
with the unread suffix, or reports failure. Start with an accumulator $a=0$.

- If no byte remains, return $\mathrm{none}$.
- Otherwise remove the first byte $c$. If $c < 128$, replace $a$ by $128a+c$ and
  continue.
- If $c\ge 128$, stop and return $\mathrm{some}(128a+(c-128),t)$, where $t$ is the
  list left after removing $c$.

The decoder accepts zero as a value and makes no check for leading zero bytes.
See the [single-integer encoder](variable-byte-code.md) and the
[raw stream decoder](variable-byte-raw-stream-decoder.md).

## Remarks

These examples illustrate the rule rather than adding conditions to it. The input
$(128)$ returns zero with an empty suffix. The input $(0,129)$ returns one with
an empty suffix.

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
