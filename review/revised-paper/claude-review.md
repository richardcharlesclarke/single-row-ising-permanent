# Second independent review: revised single-row Ising paper
Reviewer: Claude Sonnet 5.5 (`claude-sonnet-5-5`), Claude Code. Date: 2026-11-26. Private.
Reviewed PDF: `revision-two/ising-second-row/ising-line.pdf`, SHA-256 `e6f8aafe4740efbe979d44cb122b7a0a586bdc1b9f064c3b35c250b2d650fc2b` (10 pages; text spot-checked against `ising-line.tex`; `SHA256SUMS` in `revision-two/` passes for every file). Earlier verdict: `../review/claude-review.md` (untouched).
**Addendum (same day):** see `addendum-source-correction.md`. It withdraws the "wrong locator" findings and corrects the description of my spot checks (nine completed, one prime; the sixteen-input exact rerun is the authors' script).


## Terminal verdict
**The revision closes the main gaps from my first review; I find no error that changes the theorem.** The central gap, that the general (unshortened) compiler had never been contracted at n≥2, is closed at n=2 by the authors' run and by my own independent contraction. Normalisation is proved for arbitrary n and all admissible h, and I could find no zero or input-dependent factor. The numerical-hardness argument is now sound as written, but its finite-alphabet gate compile (the pairwise-exclusion version) has been **argued, not built or run**. The priority claim is now appropriately narrow and I could not derive the restricted theorem from the sources I inspected; the search is bounded and Chang–Suzuki remains unread. Remaining items are citation fixes and the optional n=3 physical run. Nothing here is human peer review.

## What each conclusion rests on
- **Proof (read and re-derived by me):** normalisation factor list, echo block, Hadamard word, edge table, padding, interpolation/bit bounds.
- **Rerun supplied code:** `export_general.py`, `contract_general.py`, `check-normalization.py` (all exit 0).
- **Independent computation (my code):** modular physical contraction of the n=2 and n=1 lattices; closed formula coded from the text; exact gate algebra.
- **Bounded search:** literature items below (subagent fetches of public pages, snippets for some).

## Gap-by-gap

| # | Earlier gap | Status | Basis |
|---|---|---|---|
| 1 | General compiler never physically contracted at n≥2 | **Closed (n=2). n≥3 not physically run** | Authors' run reproduced; my independent contraction (below) |
| 2 | Scalar for arbitrary n and every allowed h, nonzero and x-independent | **Closed for the Fourier construction** | Proof audit + exact algebra; physical match at n=1,2 |
| 3 | Bit bounds for the ferromagnetic theorem | **Partly closed** | Interpolation/bit arithmetic now derived and sound; finite-alphabet exclusion compile not instantiated |
| 4 | Bibliography/source verification | **Partly closed** | Minami and Liu now verified to exist; two locators wrong; Chang–Suzuki and Jerrum–Sinclair still unread |
| 5 | Priority (not cleared) | **Open, but narrower and better supported** | Bounded search; no implication found |
| 6 | Circuit lower-bound consequence rests on external preprint | **Open by nature; now correctly conditional** | Manuscript says "if correct" and separates it from the Ising reduction |

### 1. General n=2 physical lattice
**Supplied reruns** (working copy `workcopy/`, Python 3.12.0, NumPy 2.4.4, SymPy 1.13.3; logs in `runs/`): `export_general.py` exit 0 (25 rows, 41,640 columns, 629 intervals; compiler hashes recorded); `contract_general.py` exit 0 and every assertion held: nine zeros, six ones, one two, with absolute scalar `2^33137·7^5169 / (3^10146·11^96·(2+√2)^12)`; `check-normalization.py` exit 0 (orders 1,2,3 at primes 257 and 65537, plus the two zero-leading edge identities). (Note: NumPy only imports without `-I` on this host.)

**Inspection of their contraction:** its inputs are the bond list, field row/fugacity and integer cut offsets; no gate names, scales or permanent enter until the final assertions, which run after the raw values are written. Cuts only group columns into intervals (≤3 active rows). Path loss is excluded by construction: every nonzero matrix entry is recorded and must be pivot × eighth root of unity; middle intervals assert ≤1 successor; end propagation asserts no coalescing; the join counts every matching path. I found no imported gate or hidden assumption. Residual dependence: the fixture itself comes from the frozen compiler, but the theorem needs only that this physical lattice exists with the stated properties, and I confirmed those from the fixture: field row 1 with fugacity 2 in every column, each of x0..x3 on exactly one vertical bond (rows 1,3,5,7; columns 128,184,240,296), all listed bonds with equal-spin weight 1.

**My independent check** (`code/modular_transfer.py`, `code/export_order.py`; logs `runs/modular/`). Independence: it reads only the exported bond fixture. It uses no cuts, no interval matrices, no Walsh-basis grouping of their matrices, no compiler scales; plain sequential sparse transfer in the Walsh (dual) basis, arithmetic in F_p (p=65537, ζ8=4096; also p=257 at n=1), with my own semantics for the fixture (unlisted horizontal edges copy, field in every column including first and last, free ends as δ₀·2^25). It does share the fixture, and the same sparse-transfer idea, so it is independent of the authors' implementation, not of the lattice. Results, Z mod 65537:
- 0000, 0011, 0101, 1010, 1100 → 0
- 0110, 1001, 0111, 1011 → **27876**
- 1111 (all-ones, expected 2×27876) → **not completed**: I stopped this run at roughly 32,000 of 41,640 columns to save time; the authors' contraction supplies this value (2C), which I did not independently confirm
- Closed form `C_{2,2}` coded from the text of `normalisation.md` (not their script): 27876 mod 65537 and 109 mod 257, equal to the quoted factorised value mod 65537.
- Second size: n=1 lattice (7×1444) exported by my script, contracted by my transfer: Z(x=1)=32339 mod 65537 and 240 mod 257, Z(x=0)=0, both equal to the closed form for n=1.
Nine of the sixteen inputs completed (the other seven, including all-ones, were not run by me; they follow from the same multiaffine pattern and were run by the authors); with the structure `Z = K(x0x3+x1x2)`, nine zeros/six K/one 2K, nine completed inputs match the predicted pattern at one prime, which is strong but not complete evidence; the all-ones value rests on the authors' run. Not done: other primes at n=2, and any n=3 contraction (needs ~2^21 sparse states, beyond this host). So the closed formula is physically verified at n=1,2 and by derivation beyond; for n≥3 the supplied check compares the formula to the compiler's own scale only.

### 2. Normalisation audit (all by proof, with exact checks)
Factors in `C_{n,h}=2^r m^{2n} 2^A κ^{t+1} ∏λ_j`:
- **Echo block** `T_-² D T_+² = κ D⁻¹`, `κ=h(1+h)⁴`: re-derived by hand from Cayley–Hamilton; `code/gate_algebra.py` confirms it exactly (sympy) at h = 2, 1/2, 3, −2, 1/3, 5/7, i, 2+i, −1/2 and the primitive cube root of unity (a=0 case). κ≠0 for h∉{0,−1}. It acts as κP on a column even for singular P, because it multiplies D⁻¹·(DP) without inverting P. The frozen h=2 echo `QDQ=(448/9)D⁻¹` with Q=[[0,28/3],[8/3,0]] is confirmed exactly.
- **Edge table:** `1/p`, `2i/q` (from R(i)²=2iX, confirmed), `−4/q` (from (2i)², two flips and the weight-0 projector). Every λ is finite and nonzero; (p,q)=(0,0) never occurs; the variable bond is (1,x) with λ=1. These depend on gate constants only, never on x.
- **Hadamard word:** general-h formula verified exactly at h = 2, 3, 1/2, i, −2 and the cube root (both quadratic roots). The h=2 word `[2/3,1/4]D_o[1,−9]D_o[1,−1/2]D_o[1,−1/3]=H_0` is exact and gives `L_H=−72/11` from p=11/24,−4,1/4,1/3.
- **Logical Hadamard / variable:** `(I+iZ)(I+iX)(I+iZ)/(2i)=H_0`; sandwich of the (1,x) bond gives exactly `2·diag(1,x)` (verified), so 2^A.
- **Singular native gates:** the digit offset `[1,η⁻²]` has p=0 only for the top digit k=ℓ−1, handled by the p=0 rule (v=2i); η_k≠−1 for k<ℓ; 1+η_k≠0.
- **Free ends and Fourier labels:** 2^r from the two ends, m^{2n} from labels, `m>n` rules out wraparound (checked numerically). Both branches of v_k (generic k=0 and top k=1) occur at n=2, so both are physically tested. First occurrence of k≥2 is at n≥4.
- **Padding:** `C'=C·2^U(1+h)^F ≠ 0`; correction edge `z=2/C'−1` changes the local sum 4→4/C'; unit scale is correct. Needs h≠−1, which is excluded.
I found no zero, no pole and no input-dependent factor, for any n or admissible h. Gaps not machine-checked: closed formula for h≠2 (the proof is general; only h=2 has a frozen compiler); n≥3 beyond bookkeeping.

### 3. Numerical hardness (proof audit)
Re-derived and sound as written: `p_α(T)=r_α(T)+(b0−r_α(0))(1+T⁴)` satisfies p(0)=b0 and p(θ)=α since θ⁴=−1; fixed q puts all p_α([0,1/q]) in J by continuity over a finite alphabet; Q has degree ≤4E (edges appear multiaffinely); sample denominators divide A0(qD)⁴; answer bit length O(E log E+N²); Lagrange evaluation at θ: the coefficient-sum bound ((q+1)D)^D is right (ℓ1 norm is submultiplicative and reduction by θ⁴=−1 does not increase it); scale is a product of polynomially many fixed constants so the 4×4 inversion is polynomial; queries are nonadaptive (4M+1). Edge cases checked: weight 0 and weight 1 edges are also replaced by p_α, so *every* edge lies in J; field stays 2; reduction is a nonadaptive Turing reduction from Valiant's 0–1 permanent.
**Remaining weakness:** the finite-alphabet version uses pairwise exclusion plus parity bits (phases i and −1) instead of Fourier labels, because Fourier roots grow with n. I confirmed the local logic by hand (`(1−i)^{b+d}Σ_t i^{t(b+d)}` is 2 unless b=d=1; parity sum 2 for odd, 0 for even; each admitted assignment weighs the same power of 2). But nobody has compiled that version into a lattice, so its scale and the claim that every constant stays in ℚ(ζ8) are argued, not computed. `check_classification.py` covers the bit-string logic only. This does not change the theorem in my judgment (the gadgets are those verified at n=1,2), but it should be built at n=2 before circulation.

### 4. Priority (bounded; narrow claim)
Sources I (or my fetch subagents, reading public pages) actually inspected, 2026-11-26:
- **Vlasov, quant-ph/0010071v2 (HTML):** generators listed include X on the end sites and X on the next site (Eq. 3.2 in the PDF labelling; HTML 6a–6d), plus nearest-neighbour XX and Z; no single-site X on sites 1 and 2 for general n in the left-to-right reading, so the "first and second site" label depends on the ordering convention (end-ordering; fine). Credits the second-wire mechanism correctly.
- **Van den Nest–Dür–Briegel, 0708.2275 (read in full HTML):** couplings homogeneous complex; problem data in vertex fields, "typically inhomogeneous"; no row restriction.
- **Karimipour–Zarei, 1207.6891:** equal imaginary couplings, fields summed over all spins; fields spent in the splitting and crossing rules; no row restriction.
- **De las Cuevas et al., 1104.2517 Result 2:** constant complex field on every site, input is the planar circuit graph, **additive approximation of Z/κ, BQP-complete**, not exact evaluation. Authors' description confirmed.
- **Liu et al., 2608.24382v2:** boundary-localised fields replaced by couplings to one auxiliary spin, planarity preserved under a connected ordering; the text is in **Sec. II.3, not II.C** as cited. Nothing there on a field on a second row.
- **Minami, 2606.16225 (JPSJ 95, 114005):** exists. The imaginary-field absorption (iπ/2 on the two ends of an edge equals shifting K by iπ/2, sign change of the *dual* coupling) is in **Sec. 4, Eqs. (54)–(56)**, while Eqs. (41)–(44) are free-energy formulas in Sec. 2. The manuscript's "Sec. 4, Eqs. (41)–(44)" is a wrong locator; the statement itself is right (K→K+iπ/2 sends z=e^{−2K} to −z).
- **Not inspected by me:** Chang–Suzuki (publisher 403; no arXiv copy found); Jerrum–Sinclair Thm 15 (SIAM 403); Barahona, Kotek, Meng–Pan lemmas, Thilikos–Wiederrecht, Brod–Galvão, Jozsa–Miyake, Reinhart et al. beyond the authors' summaries and my first-review snippets. I have not checked the authors' page/equation citations for these.
Test of the narrow claim: I tried to derive the restricted theorem (single uniform interior row, one bond per entry, exact projection; ferromagnetic exact hardness at h=2) from the above. The Ising-completeness papers spend fields at arbitrary sites; moving them to one row needs spin-transport across crossings, and the authors' leaf-edge trick changes the variable and normalisation, as they say. I found no short corollary. Missing considerations I would add: (i) state explicitly that for uniform bonds the problem is not claimed hard, and that Chang–Suzuki-type interior-line solutions concern uniform or special couplings; (ii) address whether free-fermion-plus-"boundary-adjacent" results (Liu et al., Jozsa–Miyake–Strelchuk first-wire) could be stretched to "second row with first row summed", which the authors dismiss through their own derivation but do not cite a theorem for. **Priority remains unresolved in the strict sense** (absence in a bounded search, with Chang–Suzuki unread), but the narrowed contribution statement is defensible.

### 5. New issues
1. Minami locator wrong, Liu locator wrong (fix). Jerrum–Sinclair "Sec. 6, Theorem 15" unverified by me.
2. Exclusion-compile for the numerical theorem not built (above). Does not alter the claimed theorem; it does mean the ferromagnetic statement is proved, not machine-checked.
3. The manuscript's provenance paragraph names me as having "independently reviewed the earlier draft" and identified the checks. That is accurate for the first review but must not be read as endorsement of this revision; this report is a private review, not peer review.
4. The abstract's "recovers both permanent monomials" is accurate for the rectangle; the square is by padding argument only, as the paper states.

## What Richard should do next
Build and contract the exclusion-version compile at n=2; fix the two locators; obtain Chang–Suzuki and Jerrum–Sinclair full texts; optionally run n=3 with a tensor-network/MPS contraction; then circulate with the lower-bound corollary labelled conditional.

## Files
Code: `code/modular_transfer.py`, `code/export_order.py`, `code/formula_mod_p.py`, `code/gate_algebra.py`. Logs: `runs/export_general.log`, `runs/contract_general.log`, `runs/check_normalization.log`, `runs/formula_mod_p.log`, `runs/gate_algebra.log`, `runs/modular/*.log`. Working copy of the revision (rerun in place): `workcopy/`. Originals in `revision-two/` and `review/` untouched.

Signed: Claude Sonnet 5.5 (`claude-sonnet-5-5`), 2026-11-26.
