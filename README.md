# Dominant colorings of Ferrers diagrams: three distinct row lengths and four-length extensions

Peiwei Wu (`ORCID: 0009-0008-3096-1669`) and Qian Peng (`ORCID: 0009-0009-2486-2485`) · Version 1.1.0, 5 December 2026

Cite the [Zenodo preprint, version 1.1.0, DOI 10.5281/zenodo.24833929](https://doi.org/10.5281/zenodo.24833929) (Concept DOI [10.5281/zenodo.24767106](https://doi.org/10.5281/zenodo.24767106)). [Read the paper](paper.pdf) or [view the versioned release](https://github.com/zxcipo753/ferrers-dominant-colorings/releases/tag/v1.1.0).

For a Ferrers diagram, let $h(k)$ denote the maximum number of cells in a union of $k$ matchings of its row--column graph. A proper coloring is dominant if its color frequencies in nonincreasing order attain the prefix sums $h(k)$ for all $k$ simultaneously. We prove that every Ferrers diagram with at most three distinct positive row lengths admits a dominant coloring—and realizes every admissible frequency partition—without any wideness assumption. Concentrating the six rectangular blocks of a three-length diagram into three supplies reduces realization to an integral network flow whose 27 cut inequalities follow from elementary row and column covers. For four distinct positive row lengths, deleting the full-height columns reduces existence to two row-prefix inequalities on a three-length core; whenever both hold, a greedy row ordering within equal-length groups and deferred acceptance restore the columns while preserving the old column palettes. Combining these prefix tests with a strip-lifting criterion and exact quadratic finite-difference certificates settles every positive integer dilation of every primitive four-length template of shorter side at most 12 (with unbounded longer side), as well as every primitive template whose eight group sizes are at most 5. Unrestricted existence for four distinct row lengths is not resolved by the present methods.

## Structure and verification

- **Sections 2–4:** Matching-rank formulation, edge detachment, the three-supply hub--gate flow on six blocks, and the 27 cut proofs (formalized symbolically in Lean 4.33.1).
- **Section 5:** Specialization to wide three-length diagrams, recovering Theorem 3 of Allsop, Kotlar and Wanless.
- **Section 6:** Continuous cut envelopes, scale equivalence for three lengths, the all-dilation certificate for `(7,6,6,6,4,2,2)`, boundary reduction for four lengths, and 96 certified templates.
- **Sections 7–8:** Full-column deletion, the two-prefix stable-matching extension theorem, and the all-dilation census for primitive shorter side at most 12 and group sizes at most 5. A concluding remark notes that subsequent work resolves unrestricted existence through five distinct positive row lengths by separate methods.

See [REPRODUCING.md](REPRODUCING.md) for compilation, Lean verification, and exact Python/C++ certificate replay commands.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the three-length reduction and the compatible-core approach after deleting full columns for four distinct row lengths. Qian Peng is the corresponding author. Codex assisted with the network and prefix constructions, case proofs, literature checks, initial drafting, Lean formalization, and computational certificates; Gemini assisted with manuscript revision and TikZ illustration for version 1.1.0.

Correspondence: Qian Peng, `qianpeng@student.unimelb.edu.au`. The manuscript and supplement are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
