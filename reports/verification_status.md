# TAC manuscript and Lean statements, r15

Locations refer to main.tex. The exact statements, declaration locations and file digests are in mapping.json. KERNEL_CHECKED_ONLY refers to kernel evidence. The prose correspondence is a Codex review. A dash denotes a definition or proof section covered in the named modules.

|Item|Lines|Paper targets|Scope|
|---|---|---|---|
|RLS update|85–91|`TAC.manuscriptUpdate` (r15)|Equivalent to the manuscript gain using the updated inverse information matrix.|
|Assumption 1|110–112|—|Plant polynomial on the closed disk. Lean q represents manuscript order q+1. The constant term is the gain.|
|Assumption 2|114–124|—|The complete reference is observable initially. Lean w j and r j are indexed by j+1 in the paper. The conditional moment bound is path dependent.|
|Gain condition|128–134|—|All finite times on one full-measure event. See also GramCov.Defined.source_atomless_gain_defined, GramCov.GlobalActual.finite_predictable_square_shift and GramCov.TrackingEquivalence.predictable_tracking_iff_residual_rate in History.lean for lines 128–134.|
|Theorem 1|137–143|`TAC.performance11`|TAC.performance11 proves the full Performance statement for every p and every positive input order. The older endpoint is not a substitute.|
|Remark 1|145–157|`TAC.remark_one`|TAC.remark_one gives the physical tracking remainder.|
|Example 1 FIR|159–160|`TAC.example_fir`|TAC.example_fir proves the induction for arbitrary input order and zero reference.|
|Example 1 ARX|162–163|`TAC.example_polynomials`<br>`TAC.example_ideal`<br>`TAC.example_arx`|TAC.example_polynomials, TAC.example_ideal and TAC.example_arx give coprimeness, the ideal recurrence and the rank-two covariance.|
|Noise law|170–173|`TAC.noise_law`|TAC.noise_law accounts for lag reversal and normalization by the full length.|
|Lemma 1|175–189|`TAC.ls_rates`<br>`Paper002.closed_normal_equation`<br>`Paper002.closed_energy_identity`|Paper002.closed_normal_equation and closed_energy_identity yield the identities. TAC.ls_rates gives the rate conclusions.|
|Lemma 2|196–206|`TAC.lemma_two_uniform`|TAC.lemma_two_uniform chooses constants before the law, initial state and restart. The conditional event includes a strict uniform radius and the logarithmic bound for the original residual.|
|Lemma 3|223–258|`TAC.lemma_three_general`|TAC.lemma_three_general treats deterministic paths satisfying the noise law without assuming the controller.|
|Theorem 1 proof|261–282|—|performance_from_strata is applied to the two proved branches. The physical entry test alone is used to condition the success event.|
|Decomposition|288–304|—|Matched histories, stable filter projection, ideal and perturbed energy estimates.|
|Lemma 4|315–378|`TAC.lemmas_four_to_six`|TAC.lemmas_four_to_six, energyStatement. Both normalized scores and the perturbation and energy estimates on the original stopped prefixes. Conditional probability at least 3/4.|
|Lemma 5|380–490|`TAC.lemmas_four_to_six`|TAC.lemmas_four_to_six, massStatement. Conditional probability at least 7/8 for the block lower bound on the clock scale.|
|Lemma 6|492–559|`TAC.lemmas_four_to_six`|TAC.lemmas_four_to_six, gramStatement. Conditional probability at least 7/8 for all comparison directions.|
|ARX exit|561–577|—|joint11 gives the simultaneous event. performance11 applies physical_nonexit on entry before the global contradiction.|
|Lemma 7|584–616|`TAC.Fir.physical_lemma_seven`|TAC.Fir.physical_lemma_seven. Initial history, uniform matrix bound, summability and prefix order via fractional leverage.|
|FIR exit|618–662|`TAC.Fir12.sharpFixed` (r15)<br>`TAC.Fir12.sharpLocal` (r15)<br>`TAC.Fir12.physical_maxnormal` (r15)|The local event now gives leverage at most one. The all-starting-times bound is exported on the actual stopped FIR trajectory. The main theorem retains its separate FIR proof.|
|Remark 2|664–666|`TAC.remark_two12`|TAC.remark_two12 uses the random minimum eigenvalue at every restart. The conditional lower bound is 1 minus R times L to the power −s/2.|
|Lemma A.1|675–684|`TAC.MartingaleBounds.fixedscore_uniform` (r15)|K precedes the probability space. All exponents above one include s/2, 2 and s.|
|Lemma A.2|686–706|`TAC.Delayed.gramtail_uniform` (r15)|The positive multiplier precedes the probability space, filtration, dimension and lag. The additive bound is at most 256 d³ for h ≤ d. Use N=t+1.|
|Lemma B.1|710–762|`TAC.Fir12.appendixB_uniform` (r15)<br>`TAC.Fir12.physical_maxnormal` (r15)<br>`TAC.Fir12.maxnormal_uniform` (r15)<br>`TAC.Fir12.maxnormal_random_uniform` (r15)|The constant precedes δ and ρ. The physical corollary constructs H, λ and the first exit and bounds every starting index, including empty suprema. No deterministic row bound in the final result.|
