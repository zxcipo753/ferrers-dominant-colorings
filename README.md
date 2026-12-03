# Dominant colorings of Ferrers diagrams with few distinct row lengths

Peiwei Wu and Qian Peng · The University of Melbourne · Version 1.0.0, 3 December 2026

Cite the [Zenodo preprint, DOI 10.5281/zenodo.24767107](https://doi.org/10.5281/zenodo.24767107). [Read the paper](paper.pdf) or [download the versioned release](https://github.com/zxcipo753/ferrers-dominant-colorings/releases/tag/v1.0.0).

For a Ferrers diagram, let h(k) denote the maximum number of cells in a union of k matchings of its row-column graph. A dominant coloring attains these maxima simultaneously. We prove that every diagram with at most three distinct row lengths admits a dominant coloring, without a wideness hypothesis. An integral flow on six rectangles gives the prescribed color frequencies, and its cuts are controlled by row and column covers. For four distinct lengths, deleting the full-height columns reduces existence to two prefix inequalities on a single residual coloring. A stable-matching construction restores the columns whenever both inequalities hold. Using this criterion and exact integer certificates, we prove existence at every dilation when the primitive diagram has shorter side at most twelve, with no bound on its longer side. A second census covers all primitive templates whose eight group sizes are at most five. The unrestricted four-length case remains open.

## Reading the proofs

Sections 2–4 give the flow construction and its 27 cuts. Section 5 recovers the wide three-length case. Sections 7–8 give the two-prefix criterion and the four-length census. A bad residual coloring is exhibited on the five-row shape (5,4,4,3,1). The upper bound twelve applies after dividing the eight group sizes by their common divisor.

[Reproduce the checks](REPRODUCING.md). The Lean files cover the symbolic cuts and their algebraic reduction. The four-length arguments use written proofs and exact integer certificates.

## Author contributions and use of AI

Peiwei Wu and Qian Peng pursued Chow's question for diagrams with few row lengths, including the choice of a compatible core after deleting the full columns. Qian Peng is the corresponding author. Codex contributed to the flow and prefix constructions, case proofs, literature checks, manuscript drafting and revision, Lean files, and generation and testing of the computational certificates.

Correspondence: Qian Peng, qianpeng@student.unimelb.edu.au. The manuscript and supplement are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
