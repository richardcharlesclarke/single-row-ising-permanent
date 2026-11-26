# Independent AI review

Claude Sonnet 5.5 reviewed two successive drafts. The first review reconstructed the short lattice from a physical bond file before the reviewer read the manuscript or its code. The second review examined the general construction and the revised proof. The reviewers' reports were signed by the model and dated 26 November 2026.

**Read the addendum together with the second report.** It records the reviewer's corrections to the source locators and the scope of the separate implementation. The full exact contraction at matrix order two covered all 16 Boolean inputs. Claude reproduced it by running the supplied program. Claude's own separate program completed nine of the 16 inputs modulo 65,537, including the two permutation matrices. The all-ones run was stopped before its final column. Its log contains progress and supplies no all-ones result. An end-to-end run of the distinct pairwise-exclusion lattice used in the ferromagnetic counting proof remains open. The prior-work search is bounded, and full-text access to Chang and Suzuki (2004) remains a limitation. [Second report](revised-paper/claude-review.md) · [Signed addendum](revised-paper/addendum-source-correction.md)

## Reports and evidence

- [First signed review](first-review/claude-review.md), [blind-pass notes](first-review/first-pass.md), [short-lattice input](first-review/phase-one/rectangle.json) and [all 16 short-lattice values](first-review/output/boolean_values.json). The signed first report says “ten” zeros in section 1. Its raw table has nine zeros, six single coefficients and one double coefficient, totalling sixteen.
- [Manuscript examined in the second review](revised-paper/reviewed-manuscript.pdf). Its SHA-256 is `e6f8aafe4740efbe979d44cb122b7a0a586bdc1b9f064c3b35c250b2d650fc2b`.
- [Exact rerun log](revised-paper/runs/contract_general.log), [normalisation rerun log](revised-paper/runs/check_normalization.log) and [reviewer's gate checks](revised-paper/runs/gate_algebra.log). The physical bond data and construction code for this run are in the [verification supplement](../ising-followup/general-run/README.md).
- [Independent modular evaluator](revised-paper/code/modular_transfer.py) and [nine completed order-two logs plus the partial all-ones run](revised-paper/runs/modular/). The file `n1_p65537.log` in the same directory contains checks at order one under both primes.

## Reproducing the independent checks

The following commands run from the root of an extracted release. Python 3.12, NumPy 2.4.4 and SymPy 1.13.3 were used for the public-package checks. The first command block regenerates the short-lattice Boolean table in a working copy. The second block checks the independently written scale formula and exercises the column-by-column modular transfer at order one. A full-size modular spot check can take substantially longer.

~~~sh
cd review/first-review
python3 code/tiny_check.py
python3 code/eval_rectangle.py
python3 code/infer_poly.py
cd ../..
~~~

~~~sh
python3 review/revised-paper/code/formula_mod_p.py
python3 review/revised-paper/code/gate_algebra.py
python3 review/revised-paper/code/modular_transfer.py 65537 review/revised-paper/workcopy_n1.json.gz 1
~~~

The second signature and its addendum use the review workspace's original directory names. In this release `first-review/` and `revised-paper/` contain the respective reports, and the public [mathematical supplement](../ising-followup/README.md) contains the construction. The three signed documents retain their original bytes. In the two short-lattice drivers and the saved JSON input label, the original local fixture path has been changed to `phase-one/rectangle.json`. The order-one exporter locates the unchanged general compiler by a package-relative path. Those portability edits leave the mathematics and stored output values intact.
