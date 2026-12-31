# Raw variable-byte stream decoding

For a finite list $w$ of bytes from $0$ through $255$, the raw stream decoder
$\mathrm{vbDecodeList}(w)$ returns a list of natural numbers, including possible
zeros, or reports failure. Use recursion on the number of bytes:

- On the empty byte list, return $\mathrm{some}([])$, a successful empty list.
- Otherwise apply the [single-codeword decoder](variable-byte-single-codeword-decoder.md)
  to $w$. If it fails, return $\mathrm{none}$.
- If it returns a number $x$ and suffix $t$, decode $t$ recursively. Return
  $\mathrm{none}$ if that call fails; if it succeeds with a list $L$, return
  $\mathrm{some}(x::L)$, where $x::L$ prepends $x$ to $L$.

See the [variable-byte code](variable-byte-code.md) and the
[positive-gap stream decoder](variable-byte-positive-gap-decoder.md).

## Remarks

Two observations about the rule are separate from its definition. Each successful
single-word read consumes at least its terminating byte, so the recursive call has
a shorter input. For example, the two bytes $(129,128)$ decode to $(1,0)$.

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
