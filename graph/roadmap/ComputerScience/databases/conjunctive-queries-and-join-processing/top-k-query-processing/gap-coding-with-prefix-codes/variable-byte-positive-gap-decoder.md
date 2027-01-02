# Variable-byte stream decoding for positive gaps

Given any finite list $w$ of bytes from $0$ through $255$, first run the
[raw stream decoder](variable-byte-raw-stream-decoder.md). Define
$\mathrm{vbDecodePosList}(w)$ as follows:

- If raw decoding fails, including on an unterminated final word, return
  $\mathrm{none}$.
- If raw decoding succeeds but any entry is zero, return $\mathrm{none}$.
- Otherwise return $\mathrm{some}(G)$, where $G$ contains the decoded numbers in
  order, now regarded as positive integers. In particular, empty input succeeds
  with the empty list.

The positivity test does not require shortest codewords. See the
[single-integer encoder](variable-byte-code.md) and the
[stream encoder](variable-byte-stream-encoder.md).

## Remarks

These examples are not additional conditions in the definition. The input $(128)$
fails because it represents zero. The stream $(129,128)$ fails because its second
value is zero. In contrast, $(0,129)$ gives the one-entry list $(1)$ despite the
leading zero byte.

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 20 (not read; unverified).
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 (`VBENCODENUMBER`, `VBENCODE`, `VBDECODE`) and Table 5.4, pp. 96–98 (not read; unverified).
