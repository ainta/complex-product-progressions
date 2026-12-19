# The Longest Arithmetic Progression in a Complex Product Set

[Sunghyeon Jo](https://orcid.org/0009-0006-1059-3112) · QED, Georgia Tech

[Paper (PDF, 18 pages)](progressions-paper.pdf) · [LaTeX source](progressions-paper.tex) · [Verification guide](verification/README.md) · [Lean proofs](verification/lean/)

What is the longest arithmetic progression among the pairwise products of $n$ complex numbers? Writing $p_n$ for the $n$th prime, the paper proves that the maximum length is

$$
2p_n-\Theta\!\left(\frac{p_n^{2/3}}{\log p_n}\right).
$$

Every progression of asymptotically maximal length eventually contains zero and has asymptotically equal numbers of terms on either side.

## Verification

The proof of Theorem 1.1 can be read without running code. Lean 4.33.1 checks six finite bounds used in the proof. The asymptotic estimates and Theorem 1.1 as a whole are outside the formalization.

| Part of the paper | What Lean checks |
| --- | --- |
| Proposition 3.1 | The lower bound for a complex multiplicative basis of an interval |
| Lemma 4.1 | The sum of the row maxima of a nonnegative matrix with equal column sums |
| Section 5.1 | The tail bound for one row under the spacing hypothesis |
| Lemma 6.1 | The rank bound for rows with pairwise intersections of size at most one |
| Equation (33) | The weighted rank bound with a sum-of-squares error term |
| Equation (39) | The local inequality under the stated valuation and content hypotheses |

The [verification guide](verification/README.md) maps these results to the Lean declarations and gives commands for replaying the ten proof modules, auditing the axioms of 17 public theorems and running both Python checks. The Python scripts test finite examples and constants.

## Files and reproduction

- [Single-file source ZIP](progressions-hexagon-source.zip) contains the same source as [progressions-paper.tex](progressions-paper.tex), named `paper.tex` in the archive.
- [Verification ZIP](progressions-verification.zip) contains the Lean project, Python checks, instructions and results.
- [Lean ZIP](progressions-lean.zip) contains the standalone Lean project with its manifest and audit records.

To verify file integrity on Linux and build the paper with pdfLaTeX, run the following commands from the repository root.

```sh
sha256sum --check SHA256SUMS
(cd verification && sha256sum --check SHA256SUMS)
mkdir -p build
unzip -o progressions-hexagon-source.zip -d build
cd build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex || exit 1
done
```

## AI disclosure

OpenAI Codex (GPT-6.3 Astra) contributed to the mathematical arguments and literature review, generated most of the text and wrote the Lean and Python checks.
