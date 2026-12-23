# TAC verification report · r15

Source SHA-256 7e08dc7327dcb10d38639c435b2fb7c37ccc6af545343caeca96bbeb2fe1a4c6. This report supersedes earlier partial snapshots. Semantic review by Codex, with four agents collaborating on implementation. No independent human sign-off.

## Statement

TAC.performance11 has type TAC.Performance with no other parameter. MainCheck.lean prints the proposition, checks the proof and its axiom list and type-checks an application to the target. The exported statement covers all probability spaces, p ≥ 0 and manuscript input order q ≥ 1 (represented as q+1). The input polynomial has no zero in the closed unit disk. Initial information is positive definite and represents the inverse initial covariance. History functions supply only the required finite entries. The reference and innovation at Lean index j denote manuscript index j+1. LegacyPaper002/ClosedLoop.lean lines 18–64 encode the gain, unmodified certainty-equivalence input, plant and least squares update. ReferenceFiltration.lean includes all reference values and only innovations with Lean indices strictly below the current time.

The conditional mean vanishes, the conditional variance is a fixed positive constant, and a conditional absolute moment of some order strictly greater than two is uniformly finite almost surely. Bounds on the reference and higher moments may depend on the sample path. Nonzero estimated gain at every finite time is an explicit manuscript assumption. No excitation, coprimeness, exact order, gain consistency, deterministic noise bound or local probability estimate is added. For example the unit constant input polynomial, true initial gain one, zero reference, zero histories, p=0 and symmetric independent unit signs allow zero inputs and a fixed gain. This consistency example is explanatory.

The residual sum uses the true regressor prediction minus reference and logSq n is log(n) squared. Regressor energy includes the initial one. The last two conclusions are bounded average input/output energy and convergence of average squared tracking error to the variance. All four hold almost surely.

## Proof chain

* Lines 288–377. Physical11 and Mixed11 recover the true filtered rows and perturbations. The joint martingale handles the scalar residual and vector perturbation together. IdealHalf11 controls log determinant growth using stopped raw energy. Score11, Pair11, Rows11 and Two11 treat the two original score sequences, including the lag and zero initial innovation. The localized martingale mask changes no controller.
* Lines 380–490. Actual9 and Transfer9 construct the measurable test and conditional block mass. Lower11 and Sum11 apply the normal equation with prior, Schur bounds and absorption. Test11 supplies the physical test energy.
* Lines 492–559. Upper11 and Static11 supply the frozen window bound, stable inversion and product separation. Exit11 provides comparison before exit including the endpoint.
* Lines 561–577. Event11.joint11 intersects the centered-square, window and block events with the mixed estimate and both scores. The total conditional failure bound is 1/24 + 1/8 + 1/8 + 1/12 + 1/16 + 1/16 = 1/2. No independence is used. Complete11 selects constants before time and stratum, intersects with the measurable entry test and proves nonexit on the localized paths. A small stratum with impossible entry has no probability obligation. The moment level itself need not be known at restart.
* Lines 261–282. The resulting leverage bound suffices for the almost sure contradiction. FIR uses fir_entry via cooling. The local Guo and matrix stopping results are proved dependencies. No literature statement is an additional axiom.

## Paper targets

The [index](verification_status.md) and mapping.json distinguish the paper statements from earlier compatible results. The nine r15 contracts in Contracts.lean occur after the historical block. Each new theorem is also built through TAC.lean and audited in Audit.lean. The two examples, both remarks, Lemmas 1–7, Theorem 1 and the three appendix lemmas have corresponding Lean results. In Lemma 2 the constant precedes the law, initial state and restart. A rational upper bound below the radius expresses the strict supremum condition. Lemma 3 treats general deterministic plant paths. Assembly12 supplies the three conditional events at the original stopping prefixes. Remark 2 retains the random eigenvalue and original cumulative residual.

|Source lines|Earlier result|Formal r15 target and review|
|---|---|---|
|85–91|RLS.update_normal in the legacy development (Paper002.update_normal)|TAC.manuscriptUpdate recovers the printed formula using the updated covariance.|
|675–684|fixedscore|TAC.MartingaleBounds.fixedscore_uniform chooses K before the probability space, for any fixed dimension and exponent above one, including s/2, 2 and s.|
|686–706|gramtail|TAC.Delayed.gramtail_uniform chooses the multiplier before the space, filtration, dimension and lag. The additive term is 256 d h², at most 256 d³ for h ≤ d. Conditional laws allow pointwise finite conditional moments. Take p=s/2 and N=t+1.|
|286, 710–762|appendixB|maxnormal_uniform and maxnormal_random_uniform lead to TAC.Fir12.appendixB_uniform. C precedes δ and ρ. The smallness conditions hold for 0 < δ ≤ ((1−ρ)/12)² with 0 < ρ < 1. The estimate bounds the conditional s-th moment, hence its s-th root by C^(1/s).|
|584–619, 710–715|Local application in the audit|TAC.Fir12.physical_maxnormal constructs the comparison recursion, measurable first exit and actual stopped random score for all starting indices. The comparison uses the full information matrix. The sum includes precisely rows before exit and the supremum includes the exit endpoint. Empty suprema are zero.|
|619–661|local_rate and fixed with leverage ≤ 4|TAC.Fir12.sharpLocal and sharpFixed give leverage ≤ 1. Choose c small enough that Kc ≤ 1/4 and c < δ². The history condition implies δ√L ≥ 1. The latter condition is derived inside sharpFixed.|

The FIR corollaries use the local setup after conditioning at restart, with fixed positive lower bound L and initial information dominating LI. The actual minimum eigenvalue can be used as L in the conditioned problem. Initial data may be measurable at time zero. Physical_maxnormal needs no initial parameter error bound. SharpFixed uses the paper's initial error condition. The original random restart statement is TAC.remark_two12. Theorem 1 retains its existing proof, and Remark 2 uses the starting-index-zero bound. B.1 is checked independently via change of prior, localization and a monotone limit. The alternative proofs do not certify every intermediate line of the dyadic or Golden–Thompson arguments.

## Evidence and limitations

The acceptance procedure builds all libraries and checks 482 targets, including all 473 prior targets. Types.lean encodes the entire elaborated theorem type with its universes, binders and subexpressions. The verifier compares SHA-256 digests against type-sha256.json. The nine explicit new contracts and the 3779 historical contracts also type-check the stated applications. The allowed axioms are propext, Classical.choice and Quot.sound. Graph.lean records local dependencies in types and proofs. The expected closures in focus.json include the root. A separate registry checks the collective axioms of the historical list. The lists overlap. See logs/ after running verify.sh.

No outstanding mismatch was identified at the numbered statement level. The mathematics of the prose correspondence was reviewed by Codex. No automatic equivalence between the manuscript and Lean or independent human sign-off is claimed. KERNEL_CHECKED_ONLY in mapping.json describes kernel evidence under the project verifier, separate from workstation-wide registration.
