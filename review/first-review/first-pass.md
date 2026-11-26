# First pass (written before opening phase-two/). Date 2026-11-26, Claude Sonnet 5.5.

## Independent calculation
Code: code/ising_eval.py (evaluator), code/tiny_check.py (brute force vs two transfer recurrences),
code/eval_rectangle.py, code/infer_poly.py. Outputs: output/tiny_check.txt, output/eval_rectangle.log,
output/boolean_values.{json,csv}, output/infer_poly.log, output/K.txt.

Method: Z = sum over s in {0,1}^V of prod_edges (1 if agree, w_e if disagree) * prod_{s_v=1} f_v,
column transfer over the 2^5 column states with exact Gaussian-rational (Fraction) arithmetic. Written
from the problem statement; no supplied Python read or imported.
Tiny check: 8 random free rectangles (1x1,1x4,2x3,3x3,3x4,4x3,2x5,5x2), random complex rational bonds and a random
complex field at EVERY site (so end columns/rows included): brute force == full transfer == row-by-row transfer in all 8.

Result on rectangle.json (5x802): over the 16 Boolean (a,b,c,d), Z is real and equals
  Z = K * (b*c + a*d),   K = 2^631 * 7^98 / (3^184 * 11^6)  (exact; ~273-digit numerator, 95-digit denominator;
  full integers in output/K.txt).
Absolute normalization is K (not 1). Table: 0 at 10 points, K at six, 2K at (1,1,1,1).
Why 16 points determine it: a,b,c,d each label exactly one edge (counted in infer_poly.log), so Z is
multilinear in each; a multilinear polynomial in 4 variables has 16 coefficients and the 16 cube vertices
determine them uniquely (Moebius inversion). Independent check at two non-Boolean points (signed rational
(-2,3/5,7/3,-1/4); complex (1/2+i/3,-3,i,5/7)): both equal K(bc+ad) exactly.
Shared with authors: only rectangle.json (geometry, bond catalog, field row and value). Nothing else.
Observation: most horizontal bonds are 0 (a disagreement is forbidden: neighbouring spins are tied), so the
rows act as wires; a handful of non-trivial bonds (1/3, -3/4, 5/11, -5/4, 3, 2, +/-i, -1, 1, variables) form gadgets.

## Theory notes (own reasoning, before reading authors)
* Fixed height 5: transfer matrix is 32x32 -> poly time in width trivially. Any hardness claim must scale height too;
  this fixture is a certificate of a gadget, not itself a hard instance.
* Field on a row of outer boundary: all field sites lie on the outer face -> add one ghost spin joined to them by
  edges of weight depending on h (planar), global flip symmetry -> zero-field planar Ising -> Kasteleyn/Pfaffian, polynomial,
  valid for arbitrary complex weights (identity of polynomials). So boundary-row position is tractable.
* Interior row (like row 1 here, h=2): ghost vertex would cross the rows above; planarity is lost, matching
  Barahona-type hardness for planar lattices with field. Position (boundary vs interior) is therefore the
  natural dividing line; a hardness construction needs height growing, and bonds allowed to vary per edge,
  possibly 0 (hard constraints), negative or complex. Assumptions that matter: field value h (!=1,
  not a special tractable value), inhomogeneous bonds, free boundary, exact arithmetic over Q(i) vs approximation.
* Weight 0 on a disagreement and complex weights are outside "physical" ferromagnetic regime; hardness for such
  weights is weaker evidence about the physical model.

## First-pass literature search (WebSearch, standard mode, 2026-11-26; ordinary subject terms only)
Q1 "Ising model partition function #P-hard planar graph complex weights magnetic field"
Q2 "Ising partition function fixed width strip exact transfer matrix polynomial time bounded treewidth"
Q3 "computational complexity Ising model with inhomogeneous couplings planar grid with field on one row hardness"
Q4 "Ising partition function evaluation quantum computation tensor network contraction hardness 2D lattice complex weights"
Q5 "Barahona 1982 computational complexity of Ising spin glass models planar with magnetic field NP-hard"
Q6 "Ising model line defect or boundary magnetic field exactly solvable free fermion rectangle partition function field on single row"
Q7 "Ising partition function hardness square lattice grid graph Tutte polynomial #P-hard rectangular grid evaluation"
Strongest leads (from search snippets only; full texts NOT read in this pass):
 - Barahona 1982, J. Phys. A 15, 3241: NP-hardness of partition function/ground state for 2D lattices with a field (also 3D).
 - Kotek (co-authors not verified), "Complexity of Ising polynomials" (arXiv 1110.3639, Combin. Probab. Comput.): #P-hard for all but exceptional
   parameter set, even on simple bipartite planar graphs.
 - Goldberg & Guo, "Complexity of approximating complex-valued Ising and Tutte partition functions" (arXiv 1409.5627).
 - Fisher/Kasteleyn: planar zero-field tractable. Standard consequence: field on outer-face vertices tractable.
 - Plechko math-ph/0411084 (free-fermion, arbitrary bonds, zero field); Klemm (treewidth) / Bedini et al. (strips).
Gap: no hit for a theorem about a field confined to one row of a rectangle. Absence is not proof of novelty; the
Kotek and Barahona classes (uniform field, general planar graphs) may not specialise to rectangles or a single field row.
Limitations: search tool returns summaries, so statements above are unverified against the papers.
