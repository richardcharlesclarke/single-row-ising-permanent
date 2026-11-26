# Independent review: "A boundary-to-interior transition for the Ising partition polynomial"
Reviewer: Claude Sonnet 5.5 (`claude-sonnet-5-5`), Claude Code. Date: 2026-11-26. Private; nothing left this machine except generic literature queries.

## Headline conclusions
**Proof.** I found no flaw. Every identity I could check independently holds, and the proof architecture is coherent. I cannot call it sound end to end: the general-n compilation (n>=2 with the Fourier filter) was never physically contracted by anyone, including me, and the circuit lower-bound consequence rests on an external preprint I only partly read. Verdict: **sound for the checked steps; general compilation unresolved (not refuted).**
**Reproduction.** Fully reproduced. My blind evaluator, written before reading any authors' code, gives Z = K(bc+ad), K = 2^631 7^98 / (3^184 11^6), identical to the authors' prediction, with the same four variable bonds. All three supplied checks exit 0.
**Priority.** Boundary-row tractability and the exceptional fugacities are already known or standard. I found no earlier theorem for the interior-row, single-uniform-field, bond-programmable hardness. The search was shallow (snippets, no full-text reading of the closest papers), so this is **unresolved, not cleared.**

## 1. Independent calculation (first pass, before phase two)
Files: [first-pass.md](first-pass.md), [notes-start.md](notes-start.md) (what I knew at the outset), code in [code/](code/), outputs in [output/](output/).
- Evaluator [code/ising_eval.py](code/ising_eval.py): direct spin sum as column transfer (32 states), exact Gaussian-rational arithmetic. Verified against brute force on 8 random rectangles with complex fields at every site, end columns included: [output/tiny_check.txt](output/tiny_check.txt).
- 16 Boolean values: [output/boolean_values.json](output/boolean_values.json), [.csv](output/boolean_values.csv), log [output/eval_rectangle.log](output/eval_rectangle.log). Table: 0 at ten points, K at six, 2K at (1,1,1,1).
- Polynomial: each of a,b,c,d labels exactly one edge, so Z is multilinear and 16 cube vertices determine it uniquely. Z = K(bc+ad); K in [output/K.txt](output/K.txt). Normalization is K, not 1. Two extra non-Boolean assignments (signed rational; complex) match exactly: [output/infer_poly.log](output/infer_poly.log).
- Shared with the authors: only `rectangle.json`. Variable positions (V, row 1 col 56 / 120; row 3 col 184 / 248) agree with their README: [output/variable_positions.txt](output/variable_positions.txt).
- Caveat: this verifies the *gadget instance*, not the general-size proof. Height is 5, so contraction is trivial; the content is in how it was built.

## 2. Supplied checks (rerun, Python 3.12.0, SymPy 1.13.3, assertions on)
All exit status 0: [check_classification](output/run_check_classification.log), [check_normalized](output/run_check_normalized.log), [check_native](output/run_check_native.log). (My first attempt used an invalid flag and failed instantly; its output was overwritten by the rerun.)
Reconciliation: normalized check reproduces the 5x802 predictions and variable positions. The 804x804 padding is checked only for the "isolated-edge scaling" step, analytically. The native checks cover Fourier compilation at n=1 (7x364) and two **different, shorter** n=2 encodings (5x154, 9x1086). **The general Fourier compiler at n>=2 is not contracted by any supplied check**; the n=2 examples use bespoke row-choice or parity encodings. The gap from the special 2x2 example to the general proof is bridged only by the written argument.

## 3. Claim-by-claim
| Claim | Mark | Basis |
|---|---|---|
| Boundary row in VP | **sound** | Ghost spin on the outer face keeps planarity; flip symmetry gives factor 2; Fisher/Kasteleyn Pfaffian; division elimination (Strassen) is valid since degree is bounded. Same device appears in arXiv 2608.24382 for boundary fields. Not rederived symbolically; I did not construct the circuit. |
| h=1 trivial; h=0 pinned row | **sound** | Checked by brute force on 7 rectangles, every row placement ([output/challenge_checks.txt](output/challenge_checks.txt)). |
| h=-1 any row | **sound** | Odd width gives 0 by spin reversal; even width absorbed by negating paired row bonds. Brute-force confirmed in 17 cases. |
| Field echo / D^-1 (Lemma 1) | **sound** | Cayley-Hamilton algebra re-derived; numerics at cube roots of unity, i, -2, 1/2, complex h. Degenerate a=0 at h^2+h+1=0 is harmless. |
| Hadamard from field row | **sound** | Quadratic for u rederived by hand; roots finite, not 0 or -1, entries nonzero for all h not in {0,1,-1}. Float errors near h≈±1 are conditioning only ([output/hadamard_conditioning.txt](output/hadamard_conditioning.txt)). |
| Ten-step conjugation table | **sound** | Each step rederived by hand and by 8x8 matrices; Z_2 -> +XXX. |
| Signed swap, routing, logical Hadamard, w^{bd} gadget, Fourier filter | **sound** | Matrix checks; sign cancellation under reversal argued (swaps are diagonal-sign self-inverses). |
| Square padding / scalar fix | **sound** | z'=2/C'-1 identity checked algebraically; all padding scalars nonzero (h≠-1). |
| Permanent projection, one literal per edge | **unresolved** | Logic is consistent; every gadget verified; but no n>=2 run of the *general* compiler, and no check that all accumulated scalars stay nonzero and independent of x for general n beyond argument. |
| VNP membership and completeness | **sound, conditional** on Valiant (char≠2). |
| Numerical #P-hardness at h=2 (open interval in (0,1)) | **sound as argued, unresolved on detail** | Interpolation trick (p_α+(b0-p_α(0))f/f(0)) correct; non-adaptive Turing reduction. Bit-length bounds asserted, not derived in detail. |
| Circuit lower-bound consequence | **unresolved (external)** | Depends on the OpenAI preprint: border-size bound exp(c(log N)^2/(log log N)^2), char≠2, relies on companion papers; I read README/TeX excerpts via a subagent, not the PDF body, and found no refereeing status. The implication is conditional on it. |

Strongest evidence against the main claim that I tried: small-h special values (cube roots, ±i), odd width, row positions 2 and N-1, and degenerate bonds. None breaks it. Remaining plausible failure points: (i) a nonzero-scalar or independence-of-x slip in general-n bookkeeping; (ii) fixed field "in every column" in a long routed circuit.

## 4. Priority
- Known: zero-field planar tractability; boundary field via auxiliary spin (Fisher; Kasteleyn; Liu et al. arXiv 2608.24382, v1 25 Aug 2026); NP/#P-hardness of planar lattices with fields in general (Barahona 1982; Kotek, arXiv 1110.3639). These do not specialise to one uniform row of field: they use fields on many sites.
- Closest for the interior threshold: free-fermion/matchgate theory (Jozsa-Miyake; Brod arXiv 1106.1863; Vlasov), and Van den Nest-Dür-Briegel / Karimipour-Zarei (completeness of 2D Ising with programmable couplings and fields). Not read in full. My heuristic: Z_old on wire 1 is a single Majorana, on wire 2 it is cubic, which fits the second-row threshold and may make a short existing corollary possible from matchgate-plus-extra-gate results. I could not rule this out.
- Not pre-empted by anything found: interior prescribed row, one common fugacity, only bond variables, exact VNP projection, and positive rational bond hardness. Status: **unresolved**.
- Bibliography flags: Minami (JPSJ 95, 114005) unverifiable (403) and its title does not obviously concern h=-1; Chang-Suzuki authorship not confirmed from snippets; Meng-Pan full text unread. Details: [search-log.md](search-log.md).

## 5. What Richard should do before circulating
1. Run the general compiler at n=2 (and ideally 3) through an actual contraction (tensor-network or sparse simulation of ~25 wires), not only the shortcut encodings.
2. Read Van den Nest et al., Karimipour-Zarei, Brod, Vlasov, Barahona and Kotek in full and state exactly what each gives for fields confined to a row.
3. Read the OpenAI PDF and its companions; state the lower-bound consequence as conditional, and say it is an unrefereed preprint.
4. Verify or drop Minami; confirm Chang-Suzuki authorship; read Meng-Pan.
5. Provenance statement (Codex-authored, no external review) should stay prominent.

Limitations of this review: no Zenodo/Hexagon/code-search; search tool gives snippets; no formal derivation of the Pfaffian circuit; no independent run of the supplied compilers beyond their own checks.

Signed: Claude Sonnet 5.5 (`claude-sonnet-5-5`), 2026-11-26.
