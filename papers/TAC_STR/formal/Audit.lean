import Lean
import AllHistory
import TAC
#print TAC.Performance
open Lean Elab Command in
elab "#proved " n:ident : command => do
  let some (.thmInfo _) := (← getEnv).find? n.getId | throwError "Not a theorem"
#proved TAC.comparison_energy
#check @TAC.comparison_energy
#print axioms TAC.comparison_energy
#print TAC.comparison_energy
#proved TAC.comparison_pos
#check @TAC.comparison_pos
#print axioms TAC.comparison_pos
#print TAC.comparison_pos
#proved TAC.known_rows
#check @TAC.known_rows
#print axioms TAC.known_rows
#print TAC.known_rows
#proved TAC.joint_test
#check @TAC.joint_test
#print axioms TAC.joint_test
#print TAC.joint_test
#proved TAC.Appendix.increment_sum
#check @TAC.Appendix.increment_sum
#print axioms TAC.Appendix.increment_sum
#print TAC.Appendix.increment_sum
#proved TAC.Appendix.trace_identity
#check @TAC.Appendix.trace_identity
#print axioms TAC.Appendix.trace_identity
#print TAC.Appendix.trace_identity
#proved TAC.Appendix.trace_initial
#check @TAC.Appendix.trace_initial
#print axioms TAC.Appendix.trace_initial
#print TAC.Appendix.trace_initial
#proved TAC.Appendix.trace_drop
#check @TAC.Appendix.trace_drop
#print axioms TAC.Appendix.trace_drop
#print TAC.Appendix.trace_drop
#proved TAC.Appendix.normal_weights
#check @TAC.Appendix.normal_weights
#print axioms TAC.Appendix.normal_weights
#print TAC.Appendix.normal_weights
#proved TAC.Appendix.firstAt_spec
#check @TAC.Appendix.firstAt_spec
#print axioms TAC.Appendix.firstAt_spec
#print TAC.Appendix.firstAt_spec
#proved TAC.Appendix.chain_step
#check @TAC.Appendix.chain_step
#print axioms TAC.Appendix.chain_step
#print TAC.Appendix.chain_step
#proved TAC.Appendix.chain_end
#check @TAC.Appendix.chain_end
#print axioms TAC.Appendix.chain_end
#print TAC.Appendix.chain_end
#proved TAC.Appendix.firstAt_measurable
#check @TAC.Appendix.firstAt_measurable
#print axioms TAC.Appendix.firstAt_measurable
#print TAC.Appendix.firstAt_measurable
#proved TAC.Appendix.firstAt_stable
#check @TAC.Appendix.firstAt_stable
#print axioms TAC.Appendix.firstAt_stable
#print TAC.Appendix.firstAt_stable
#proved TAC.Appendix.pair_cover
#check @TAC.Appendix.pair_cover
#print axioms TAC.Appendix.pair_cover
#print TAC.Appendix.pair_cover
#proved TAC.Appendix.chain_telescope
#check @TAC.Appendix.chain_telescope
#print axioms TAC.Appendix.chain_telescope
#print TAC.Appendix.chain_telescope
#proved TAC.Appendix.absorb
#check @TAC.Appendix.absorb
#print axioms TAC.Appendix.absorb
#print TAC.Appendix.absorb
#proved TAC.Arx.predictable_abel
#check @TAC.Arx.predictable_abel
#print axioms TAC.Arx.predictable_abel
#print TAC.Arx.predictable_abel
#proved TAC.Arx.absorb_regressor
#check @TAC.Arx.absorb_regressor
#print axioms TAC.Arx.absorb_regressor
#print TAC.Arx.absorb_regressor
#proved TAC.Arx.absorb_lyapunov
#check @TAC.Arx.absorb_lyapunov
#print axioms TAC.Arx.absorb_lyapunov
#print TAC.Arx.absorb_lyapunov
#proved TAC.Arx.test_normal
#check @TAC.Arx.test_normal
#print axioms TAC.Arx.test_normal
#print TAC.Arx.test_normal
#proved TAC.Arx.bessel
#check @TAC.Arx.bessel
#print axioms TAC.Arx.bessel
#print TAC.Arx.bessel
#proved TAC.Arx.gram_hardy
#check @TAC.Arx.gram_hardy
#print axioms TAC.Arx.gram_hardy
#print TAC.Arx.gram_hardy
#proved TAC.Arx.cumulative_noise
#check @TAC.Arx.cumulative_noise
#print axioms TAC.Arx.cumulative_noise
#print TAC.Arx.cumulative_noise
#proved TAC.Arx.noise_products
#check @TAC.Arx.noise_products
#print axioms TAC.Arx.noise_products
#print TAC.Arx.noise_products
#proved TAC.Arx.product_separation
#check @TAC.Arx.product_separation
#print axioms TAC.Arx.product_separation
#print TAC.Arx.product_separation
#proved TAC.Arx.gram_closure
#check @TAC.Arx.gram_closure
#print axioms TAC.Arx.gram_closure
#print TAC.Arx.gram_closure
#proved TAC.Arx.no_first_exit
#check @TAC.Arx.no_first_exit
#print axioms TAC.Arx.no_first_exit
#print TAC.Arx.no_first_exit
#proved TAC.arx_local12
#check @TAC.arx_local12
#print axioms TAC.arx_local12
#print TAC.arx_local12
#proved TAC.arx_weighted_event
#check @TAC.arx_weighted_event
#print axioms TAC.arx_weighted_event
#print TAC.arx_weighted_event
#proved TAC.arx_square_data
#check @TAC.arx_square_data
#print axioms TAC.arx_square_data
#print TAC.arx_square_data
#proved TAC.arx_square_event
#check @TAC.arx_square_event
#print axioms TAC.arx_square_event
#print TAC.arx_square_event
#proved TAC.closed_log_budget
#check @TAC.closed_log_budget
#print axioms TAC.closed_log_budget
#print TAC.closed_log_budget
#proved TAC.weighted_to_log
#check @TAC.weighted_to_log
#print axioms TAC.weighted_to_log
#print TAC.weighted_to_log
#proved TAC.weighted_restart
#check @TAC.weighted_restart
#print axioms TAC.weighted_restart
#print TAC.weighted_restart
#proved TAC.lyapunov_prefix
#check @TAC.lyapunov_prefix
#print axioms TAC.lyapunov_prefix
#print TAC.lyapunov_prefix
#proved TAC.mixed_prefix
#check @TAC.mixed_prefix
#print axioms TAC.mixed_prefix
#print TAC.mixed_prefix
#proved TAC.mixed_unbounded
#check @TAC.mixed_unbounded
#print axioms TAC.mixed_unbounded
#print TAC.mixed_unbounded
#proved TAC.restart_energy
#check @TAC.restart_energy
#print axioms TAC.restart_energy
#print TAC.restart_energy
#proved TAC.difference_series
#check @TAC.difference_series
#print axioms TAC.difference_series
#print TAC.difference_series
#proved TAC.arx_transfer
#check @TAC.arx_transfer
#print axioms TAC.arx_transfer
#print TAC.arx_transfer
#proved TAC.arx_split
#check @TAC.arx_split
#print axioms TAC.arx_split
#print TAC.arx_split
#proved TAC.arx_conditional_loss
#check @TAC.arx_conditional_loss
#print axioms TAC.arx_conditional_loss
#print TAC.arx_conditional_loss
#proved TAC.arx_safe_event
#check @TAC.arx_safe_event
#print axioms TAC.arx_safe_event
#print TAC.arx_safe_event
#proved TAC.arx_comparison
#check @TAC.arx_comparison
#print axioms TAC.arx_comparison
#print TAC.arx_comparison
#proved TAC.arx_budget_event
#check @TAC.arx_budget_event
#print axioms TAC.arx_budget_event
#print TAC.arx_budget_event
#proved TAC.closed_rate_of_entry_and_leverage
#check @TAC.closed_rate_of_entry_and_leverage
#print axioms TAC.closed_rate_of_entry_and_leverage
#print TAC.closed_rate_of_entry_and_leverage
#proved TAC.closed_rate_reduction
#check @TAC.closed_rate_reduction
#print axioms TAC.closed_rate_reduction
#print TAC.closed_rate_reduction
#proved TAC.lemmas_four_to_six
#check @TAC.lemmas_four_to_six
#print axioms TAC.lemmas_four_to_six
#print TAC.lemmas_four_to_six
#proved TAC.Blocks.clock
#check @TAC.Blocks.clock
#print axioms TAC.Blocks.clock
#print TAC.Blocks.clock
#proved TAC.Blocks.stopped_lower
#check @TAC.Blocks.stopped_lower
#print axioms TAC.Blocks.stopped_lower
#print TAC.Blocks.stopped_lower
#proved TAC.Blocks.clip_drift
#check @TAC.Blocks.clip_drift
#print axioms TAC.Blocks.clip_drift
#print TAC.Blocks.clip_drift
#proved TAC.Blocks.variance_sum
#check @TAC.Blocks.variance_sum
#print axioms TAC.Blocks.variance_sum
#print TAC.Blocks.variance_sum
#proved TAC.Blocks.lower
#check @TAC.Blocks.lower
#print axioms TAC.Blocks.lower
#print TAC.Blocks.lower
#proved TAC.Blocks.weighted_moment
#check @TAC.Blocks.weighted_moment
#print axioms TAC.Blocks.weighted_moment
#print TAC.Blocks.weighted_moment
#proved TAC.Blocks.adjacent_power
#check @TAC.Blocks.adjacent_power
#print axioms TAC.Blocks.adjacent_power
#print TAC.Blocks.adjacent_power
#proved TAC.project_budget
#check @TAC.project_budget
#print axioms TAC.project_budget
#print TAC.project_budget
#proved TAC.budget_step
#check @TAC.budget_step
#print axioms TAC.budget_step
#print TAC.budget_step
#proved TAC.budget_total
#check @TAC.budget_total
#print axioms TAC.budget_total
#print TAC.budget_total
#proved TAC.normalized_budget
#check @TAC.normalized_budget
#print axioms TAC.normalized_budget
#print TAC.normalized_budget
#proved TAC.predictable_event
#check @TAC.predictable_event
#print axioms TAC.predictable_event
#print TAC.predictable_event
#proved TAC.normalize_difference
#check @TAC.normalize_difference
#print axioms TAC.normalize_difference
#print TAC.normalize_difference
#proved TAC.predictable_stopped
#check @TAC.predictable_stopped
#print axioms TAC.predictable_stopped
#print TAC.predictable_stopped
#proved TAC.symbol_circle
#check @TAC.symbol_circle
#print axioms TAC.symbol_circle
#print TAC.symbol_circle
#proved TAC.weighted_circle
#check @TAC.weighted_circle
#print axioms TAC.weighted_circle
#print TAC.weighted_circle
#proved TAC.symbol_contradiction
#check @TAC.symbol_contradiction
#print axioms TAC.symbol_contradiction
#print TAC.symbol_contradiction
#proved TAC.prefix_filter_bound
#check @TAC.prefix_filter_bound
#print axioms TAC.prefix_filter_bound
#print TAC.prefix_filter_bound
#proved TAC.window_envelope
#check @TAC.window_envelope
#print axioms TAC.window_envelope
#print TAC.window_envelope
#proved TAC.projected_window_decay
#check @TAC.projected_window_decay
#print axioms TAC.projected_window_decay
#print TAC.projected_window_decay
#proved TAC.Delayed.clipped_integral
#check @TAC.Delayed.clipped_integral
#print axioms TAC.Delayed.clipped_integral
#print TAC.Delayed.clipped_integral
#proved TAC.Delayed.mean_quad
#check @TAC.Delayed.mean_quad
#print axioms TAC.Delayed.mean_quad
#print TAC.Delayed.mean_quad
#proved TAC.Delayed.clip_entries
#check @TAC.Delayed.clip_entries
#print axioms TAC.Delayed.clip_entries
#print TAC.Delayed.clip_entries
#proved TAC.Delayed.law_psd
#check @TAC.Delayed.law_psd
#print axioms TAC.Delayed.law_psd
#print TAC.Delayed.law_psd
#proved TAC.Delayed.law_clip
#check @TAC.Delayed.law_clip
#print axioms TAC.Delayed.law_clip
#print TAC.Delayed.law_clip
#proved TAC.Delayed.mean_measurable
#check @TAC.Delayed.mean_measurable
#print axioms TAC.Delayed.mean_measurable
#print TAC.Delayed.mean_measurable
#proved TAC.Delayed.entries
#check @TAC.Delayed.entries
#print axioms TAC.Delayed.entries
#print TAC.Delayed.entries
#proved TAC.Delayed.law_order
#check @TAC.Delayed.law_order
#print axioms TAC.Delayed.law_order
#print TAC.Delayed.law_order
#proved TAC.Delayed.gramtail
#check @TAC.Delayed.gramtail
#print axioms TAC.Delayed.gramtail
#print TAC.Delayed.gramtail
#proved TAC.clock12
#check @TAC.clock12
#print axioms TAC.clock12
#print TAC.clock12
#proved TAC.comparison12
#check @TAC.comparison12
#print axioms TAC.comparison12
#print TAC.comparison12
#proved TAC.stopping12
#check @TAC.stopping12
#print axioms TAC.stopping12
#print TAC.stopping12
#proved TAC.performance11
#check @TAC.performance11
#print axioms TAC.performance11
#print TAC.performance11
#proved TAC.path_rate
#check @TAC.path_rate
#print axioms TAC.path_rate
#print TAC.path_rate
#proved TAC.cooling_threshold
#check @TAC.cooling_threshold
#print axioms TAC.cooling_threshold
#print TAC.cooling_threshold
#proved TAC.tail_set
#check @TAC.tail_set
#print axioms TAC.tail_set
#print TAC.tail_set
#proved TAC.fir_tail_budget
#check @TAC.fir_tail_budget
#print axioms TAC.fir_tail_budget
#print TAC.fir_tail_budget
#proved TAC.fir_entry
#check @TAC.fir_entry
#print axioms TAC.fir_entry
#print TAC.fir_entry
#proved TAC.fir_performance
#check @TAC.fir_performance
#print axioms TAC.fir_performance
#print TAC.fir_performance
#proved TAC.Delayed.delayed_comparison
#check @TAC.Delayed.delayed_comparison
#print axioms TAC.Delayed.delayed_comparison
#print TAC.Delayed.delayed_comparison
#proved TAC.Delayed.clip_bounds
#check @TAC.Delayed.clip_bounds
#print axioms TAC.Delayed.clip_bounds
#print TAC.Delayed.clip_bounds
#proved TAC.Delayed.trace_measurable
#check @TAC.Delayed.trace_measurable
#print axioms TAC.Delayed.trace_measurable
#print TAC.Delayed.trace_measurable
#proved TAC.Delayed.clip_measurable
#check @TAC.Delayed.clip_measurable
#print axioms TAC.Delayed.clip_measurable
#print TAC.Delayed.clip_measurable
#proved TAC.Delayed.trace_delayed_lower
#check @TAC.Delayed.trace_delayed_lower
#print axioms TAC.Delayed.trace_delayed_lower
#print TAC.Delayed.trace_delayed_lower
#proved TAC.Arx.row_norm
#check @TAC.Arx.row_norm
#print axioms TAC.Arx.row_norm
#print TAC.Arx.row_norm
#proved TAC.Arx.row_product
#check @TAC.Arx.row_product
#print axioms TAC.Arx.row_product
#print TAC.Arx.row_product
#proved TAC.Arx.diagonal
#check @TAC.Arx.diagonal
#print axioms TAC.Arx.diagonal
#print TAC.Arx.diagonal
#proved TAC.noise_direction_bound
#check @TAC.noise_direction_bound
#print axioms TAC.noise_direction_bound
#print TAC.noise_direction_bound
#proved TAC.tail_zero
#check @TAC.tail_zero
#print axioms TAC.tail_zero
#print TAC.tail_zero
#proved TAC.projection_edges
#check @TAC.projection_edges
#print axioms TAC.projection_edges
#print TAC.projection_edges
#proved TAC.energy11
#check @TAC.energy11
#print axioms TAC.energy11
#print TAC.energy11
#proved TAC.energy_good9
#check @TAC.energy_good9
#print axioms TAC.energy_good9
#print TAC.energy_good9
#proved TAC.quiet_index
#check @TAC.quiet_index
#print axioms TAC.quiet_index
#print TAC.quiet_index
#proved TAC.late_bounds
#check @TAC.late_bounds
#print axioms TAC.late_bounds
#print TAC.late_bounds
#proved TAC.ae_rate
#check @TAC.ae_rate
#print axioms TAC.ae_rate
#print TAC.ae_rate
#proved TAC.rate_measurable
#check @TAC.rate_measurable
#print axioms TAC.rate_measurable
#print TAC.rate_measurable
#proved TAC.entry11
#check @TAC.entry11
#print axioms TAC.entry11
#print TAC.entry11
#proved TAC.history_entry12
#check @TAC.history_entry12
#print axioms TAC.history_entry12
#print TAC.history_entry12
#proved TAC.noise_envelope
#check @TAC.noise_envelope
#print axioms TAC.noise_envelope
#print TAC.noise_envelope
#proved TAC.impulse_envelope
#check @TAC.impulse_envelope
#print axioms TAC.impulse_envelope
#print TAC.impulse_envelope
#proved TAC.joint11
#check @TAC.joint11
#print axioms TAC.joint11
#print TAC.joint11
#proved TAC.fir_zero
#check @TAC.fir_zero
#print axioms TAC.fir_zero
#print TAC.fir_zero
#proved TAC.remark_one
#check @TAC.remark_one
#print axioms TAC.remark_one
#print TAC.remark_one
#proved TAC.example_fir
#check @TAC.example_fir
#print axioms TAC.example_fir
#print TAC.example_fir
#proved TAC.example_polynomials
#check @TAC.example_polynomials
#print axioms TAC.example_polynomials
#print TAC.example_polynomials
#proved TAC.example_ideal
#check @TAC.example_ideal
#print axioms TAC.example_ideal
#print TAC.example_ideal
#proved TAC.example_arx
#check @TAC.example_arx
#print axioms TAC.example_arx
#print TAC.example_arx
#proved TAC.theta_nonzero
#check @TAC.theta_nonzero
#print axioms TAC.theta_nonzero
#print TAC.theta_nonzero
#proved TAC.selected_exclusion
#check @TAC.selected_exclusion
#print axioms TAC.selected_exclusion
#print TAC.selected_exclusion
#proved TAC.ideal_point11
#check @TAC.ideal_point11
#print axioms TAC.ideal_point11
#print TAC.ideal_point11
#proved TAC.stopped11
#check @TAC.stopped11
#print axioms TAC.stopped11
#print TAC.stopped11
#proved TAC.causal_peak
#check @TAC.causal_peak
#print axioms TAC.causal_peak
#print TAC.causal_peak
#proved TAC.noise_zero
#check @TAC.noise_zero
#print axioms TAC.noise_zero
#print TAC.noise_zero
#proved TAC.actual_peak
#check @TAC.actual_peak
#print axioms TAC.actual_peak
#print TAC.actual_peak
#proved TAC.noise_peak
#check @TAC.noise_peak
#print axioms TAC.noise_peak
#print TAC.noise_peak
#proved TAC.physical_nonexit
#check @TAC.physical_nonexit
#print axioms TAC.physical_nonexit
#print TAC.physical_nonexit
#proved TAC.exit_projection
#check @TAC.exit_projection
#print axioms TAC.exit_projection
#print TAC.exit_projection
#proved TAC.score_excludes_exit
#check @TAC.score_excludes_exit
#print axioms TAC.score_excludes_exit
#print TAC.score_excludes_exit
#proved TAC.filter_budget
#check @TAC.filter_budget
#print axioms TAC.filter_budget
#print TAC.filter_budget
#proved TAC.filtered_score
#check @TAC.filtered_score
#print axioms TAC.filtered_score
#print TAC.filtered_score
#proved TAC.Blocks.test_finite
#check @TAC.Blocks.test_finite
#print axioms TAC.Blocks.test_finite
#print TAC.Blocks.test_finite
#proved TAC.Fir.leverage_compare
#check @TAC.Fir.leverage_compare
#print axioms TAC.Fir.leverage_compare
#print TAC.Fir.leverage_compare
#proved TAC.Fir.budget
#check @TAC.Fir.budget
#print axioms TAC.Fir.budget
#print TAC.Fir.budget
#proved TAC.Fir.deterministic
#check @TAC.Fir.deterministic
#print axioms TAC.Fir.deterministic
#print TAC.Fir.deterministic
#proved TAC.Fir.thresholds
#check @TAC.Fir.thresholds
#print axioms TAC.Fir.thresholds
#print TAC.Fir.thresholds
#proved TAC.Fir.lemma_seven
#check @TAC.Fir.lemma_seven
#print axioms TAC.Fir.lemma_seven
#print TAC.Fir.lemma_seven
#proved TAC.Fir.ideal_history
#check @TAC.Fir.ideal_history
#print axioms TAC.Fir.ideal_history
#print TAC.Fir.ideal_history
#proved TAC.Fir.fir_det
#check @TAC.Fir.fir_det
#print axioms TAC.Fir.fir_det
#print TAC.Fir.fir_det
#proved TAC.Fir.recurrence
#check @TAC.Fir.recurrence
#print axioms TAC.Fir.recurrence
#print TAC.Fir.recurrence
#proved TAC.Fir12.change_prior
#check @TAC.Fir12.change_prior
#print axioms TAC.Fir12.change_prior
#print TAC.Fir12.change_prior
#proved TAC.Fir12.score
#check @TAC.Fir12.score
#print axioms TAC.Fir12.score
#print TAC.Fir12.score
#proved TAC.Fir12.local_rate
#check @TAC.Fir12.local_rate
#print axioms TAC.Fir12.local_rate
#print TAC.Fir12.local_rate
#proved TAC.Fir12.maxnormal
#check @TAC.Fir12.maxnormal
#print axioms TAC.Fir12.maxnormal
#print TAC.Fir12.maxnormal
#proved TAC.Fir12.strata
#check @TAC.Fir12.strata
#print axioms TAC.Fir12.strata
#print TAC.Fir12.strata
#proved TAC.Fir12.known
#check @TAC.Fir12.known
#print axioms TAC.Fir12.known
#print TAC.Fir12.known
#proved TAC.Fir12.fixed
#check @TAC.Fir12.fixed
#print axioms TAC.Fir12.fixed
#print TAC.Fir12.fixed
#proved TAC.Fir12.remark2
#check @TAC.Fir12.remark2
#print axioms TAC.Fir12.remark2
#print TAC.Fir12.remark2
#proved TAC.Fir8.move
#check @TAC.Fir8.move
#print axioms TAC.Fir8.move
#print TAC.Fir8.move
#proved TAC.Fir8.short
#check @TAC.Fir8.short
#print axioms TAC.Fir8.short
#print TAC.Fir8.short
#proved TAC.Fir8.rows
#check @TAC.Fir8.rows
#print axioms TAC.Fir8.rows
#print TAC.Fir8.rows
#proved TAC.Fir8.lag_uniform
#check @TAC.Fir8.lag_uniform
#print axioms TAC.Fir8.lag_uniform
#print TAC.Fir8.lag_uniform
#proved TAC.Fir8.history
#check @TAC.Fir8.history
#print axioms TAC.Fir8.history
#print TAC.Fir8.history
#proved TAC.Fir8.uniform
#check @TAC.Fir8.uniform
#print axioms TAC.Fir8.uniform
#print TAC.Fir8.uniform
#proved TAC.Fir8.inverse_scaled
#check @TAC.Fir8.inverse_scaled
#print axioms TAC.Fir8.inverse_scaled
#print TAC.Fir8.inverse_scaled
#proved TAC.Fir8.exclude_scaled
#check @TAC.Fir8.exclude_scaled
#print axioms TAC.Fir8.exclude_scaled
#print TAC.Fir8.exclude_scaled
#proved TAC.Fir8.absorb
#check @TAC.Fir8.absorb
#print axioms TAC.Fir8.absorb
#print TAC.Fir8.absorb
#proved TAC.Fir8.weight
#check @TAC.Fir8.weight
#print axioms TAC.Fir8.weight
#print TAC.Fir8.weight
#proved TAC.Fir9.previous
#check @TAC.Fir9.previous
#print axioms TAC.Fir9.previous
#print TAC.Fir9.previous
#proved TAC.Fir9.residual
#check @TAC.Fir9.residual
#print axioms TAC.Fir9.residual
#print TAC.Fir9.residual
#proved TAC.Fir9.nonexit
#check @TAC.Fir9.nonexit
#print axioms TAC.Fir9.nonexit
#print TAC.Fir9.nonexit
#proved TAC.Fir9.safe
#check @TAC.Fir9.safe
#print axioms TAC.Fir9.safe
#print TAC.Fir9.safe
#proved TAC.FirActual.cross_gain
#check @TAC.FirActual.cross_gain
#print axioms TAC.FirActual.cross_gain
#print TAC.FirActual.cross_gain
#proved TAC.FirActual.weighted_increment
#check @TAC.FirActual.weighted_increment
#print axioms TAC.FirActual.weighted_increment
#print TAC.FirActual.weighted_increment
#proved TAC.FirActual.lag_sum
#check @TAC.FirActual.lag_sum
#print axioms TAC.FirActual.lag_sum
#print TAC.FirActual.lag_sum
#proved TAC.FirActual.exclude
#check @TAC.FirActual.exclude
#print axioms TAC.FirActual.exclude
#print TAC.FirActual.exclude
#proved TAC.FirActual.actual_update
#check @TAC.FirActual.actual_update
#print axioms TAC.FirActual.actual_update
#print TAC.FirActual.actual_update
#proved TAC.FirFilter.inverse_exit
#check @TAC.FirFilter.inverse_exit
#print axioms TAC.FirFilter.inverse_exit
#print TAC.FirFilter.inverse_exit
#proved TAC.FirNew.ideal_fixed
#check @TAC.FirNew.ideal_fixed
#print axioms TAC.FirNew.ideal_fixed
#print TAC.FirNew.ideal_fixed
#proved TAC.FirNew.physical_filter
#check @TAC.FirNew.physical_filter
#print axioms TAC.FirNew.physical_filter
#print TAC.FirNew.physical_filter
#proved TAC.FirNew.physical_bound
#check @TAC.FirNew.physical_bound
#print axioms TAC.FirNew.physical_bound
#print TAC.FirNew.physical_bound
#proved TAC.Fir8.physical
#check @TAC.Fir8.physical
#print axioms TAC.Fir8.physical
#print TAC.Fir8.physical
#proved TAC.FirNew.projection
#check @TAC.FirNew.projection
#print axioms TAC.FirNew.projection
#print TAC.FirNew.projection
#proved TAC.FirNew.lag
#check @TAC.FirNew.lag
#print axioms TAC.FirNew.lag
#print TAC.FirNew.lag
#proved TAC.FirNew.projected_bound
#check @TAC.FirNew.projected_bound
#print axioms TAC.FirNew.projected_bound
#print TAC.FirNew.projected_bound
#proved TAC.FirNew.no_exit
#check @TAC.FirNew.no_exit
#print axioms TAC.FirNew.no_exit
#print TAC.FirNew.no_exit
#proved TAC.FirNew.past_row
#check @TAC.FirNew.past_row
#print axioms TAC.FirNew.past_row
#print TAC.FirNew.past_row
#proved TAC.FirNew.firfiltered
#check @TAC.FirNew.firfiltered
#print axioms TAC.FirNew.firfiltered
#print TAC.FirNew.firfiltered
#proved TAC.FirNew.propagation
#check @TAC.FirNew.propagation
#print axioms TAC.FirNew.propagation
#print TAC.FirNew.propagation
#proved TAC.FirNew.scaled
#check @TAC.FirNew.scaled
#print axioms TAC.FirNew.scaled
#print TAC.FirNew.scaled
#proved TAC.FirNext.safe_leverage
#check @TAC.FirNext.safe_leverage
#print axioms TAC.FirNext.safe_leverage
#print TAC.FirNext.safe_leverage
#proved TAC.Fir12.padding_measurable
#check @TAC.Fir12.padding_measurable
#print axioms TAC.Fir12.padding_measurable
#print TAC.Fir12.padding_measurable
#proved TAC.Fir12.padding_history
#check @TAC.Fir12.padding_history
#print axioms TAC.Fir12.padding_history
#print TAC.Fir12.padding_history
#proved TAC.Fir12.padding
#check @TAC.Fir12.padding
#print axioms TAC.Fir12.padding
#print TAC.Fir12.padding
#proved TAC.Fir12.padding_past
#check @TAC.Fir12.padding_past
#print axioms TAC.Fir12.padding_past
#print TAC.Fir12.padding_past
#proved TAC.Fir12.row_bound
#check @TAC.Fir12.row_bound
#print axioms TAC.Fir12.row_bound
#print TAC.Fir12.row_bound
#proved TAC.Fir9.stopping
#check @TAC.Fir9.stopping
#print axioms TAC.Fir9.stopping
#print TAC.Fir9.stopping
#proved TAC.Fir12.appendixB
#check @TAC.Fir12.appendixB
#print axioms TAC.Fir12.appendixB
#print TAC.Fir12.appendixB
#proved TAC.select12
#check @TAC.select12
#print axioms TAC.select12
#print TAC.select12
#proved TAC.two_mono12
#check @TAC.two_mono12
#print axioms TAC.two_mono12
#print TAC.two_mono12
#proved TAC.Arx.tail_row
#check @TAC.Arx.tail_row
#print axioms TAC.Arx.tail_row
#print TAC.Arx.tail_row
#proved TAC.Arx.gram_join
#check @TAC.Arx.gram_join
#print axioms TAC.Arx.gram_join
#print TAC.Arx.gram_join
#proved TAC.Arx.products_summed
#check @TAC.Arx.products_summed
#print axioms TAC.Arx.products_summed
#print TAC.Arx.products_summed
#proved TAC.Arx.compare_summed
#check @TAC.Arx.compare_summed
#print axioms TAC.Arx.compare_summed
#print TAC.Arx.compare_summed
#proved TAC.Arx.gram_from_diagonal
#check @TAC.Arx.gram_from_diagonal
#print axioms TAC.Arx.gram_from_diagonal
#print TAC.Arx.gram_from_diagonal
#proved TAC.Arx.actual_window
#check @TAC.Arx.actual_window
#print axioms TAC.Arx.actual_window
#print TAC.Arx.actual_window
#proved TAC.Arx.sum_windows
#check @TAC.Arx.sum_windows
#print axioms TAC.Arx.sum_windows
#print TAC.Arx.sum_windows
#proved TAC.Blocks.restricted
#check @TAC.Blocks.restricted
#print axioms TAC.Blocks.restricted
#print TAC.Blocks.restricted
#proved TAC.Blocks.schur
#check @TAC.Blocks.schur
#print axioms TAC.Blocks.schur
#print TAC.Blocks.schur
#proved TAC.Blocks.physical_schur
#check @TAC.Blocks.physical_schur
#print axioms TAC.Blocks.physical_schur
#print TAC.Blocks.physical_schur
#proved TAC.MartingaleBounds.high_step
#check @TAC.MartingaleBounds.high_step
#print axioms TAC.MartingaleBounds.high_step
#print TAC.MartingaleBounds.high_step
#proved TAC.MartingaleBounds.high_scalar_of_step
#check @TAC.MartingaleBounds.high_scalar_of_step
#print axioms TAC.MartingaleBounds.high_scalar_of_step
#print TAC.MartingaleBounds.high_scalar_of_step
#proved TAC.MartingaleBounds.high_scalar
#check @TAC.MartingaleBounds.high_scalar
#print axioms TAC.MartingaleBounds.high_scalar
#print TAC.MartingaleBounds.high_scalar
#proved TAC.MartingaleBounds.weight_finite
#check @TAC.MartingaleBounds.weight_finite
#print axioms TAC.MartingaleBounds.weight_finite
#print TAC.MartingaleBounds.weight_finite
#proved TAC.MartingaleBounds.high_real
#check @TAC.MartingaleBounds.high_real
#print axioms TAC.MartingaleBounds.high_real
#print TAC.MartingaleBounds.high_real
#proved TAC.MartingaleBounds.high_algebra
#check @TAC.MartingaleBounds.high_algebra
#print axioms TAC.MartingaleBounds.high_algebra
#print TAC.MartingaleBounds.high_algebra
#proved TAC.MartingaleBounds.high_vector_of_scalar
#check @TAC.MartingaleBounds.high_vector_of_scalar
#print axioms TAC.MartingaleBounds.high_vector_of_scalar
#print TAC.MartingaleBounds.high_vector_of_scalar
#proved TAC.MartingaleBounds.fixedscore_of_scalar
#check @TAC.MartingaleBounds.fixedscore_of_scalar
#print axioms TAC.MartingaleBounds.fixedscore_of_scalar
#print TAC.MartingaleBounds.fixedscore_of_scalar
#proved TAC.MartingaleBounds.fixedscore
#check @TAC.MartingaleBounds.fixedscore
#print axioms TAC.MartingaleBounds.fixedscore
#print TAC.MartingaleBounds.fixedscore
#proved TAC.history_direction
#check @TAC.history_direction
#print axioms TAC.history_direction
#print TAC.history_direction
#proved TAC.lag_degrees
#check @TAC.lag_degrees
#print axioms TAC.lag_degrees
#print TAC.lag_degrees
#proved TAC.filter_agree
#check @TAC.filter_agree
#print axioms TAC.filter_agree
#print TAC.filter_agree
#proved TAC.trajectory_direction
#check @TAC.trajectory_direction
#print axioms TAC.trajectory_direction
#print TAC.trajectory_direction
#proved TAC.ideal_prefix11
#check @TAC.ideal_prefix11
#print axioms TAC.ideal_prefix11
#print TAC.ideal_prefix11
#proved TAC.ideal_upper11
#check @TAC.ideal_upper11
#print axioms TAC.ideal_upper11
#print TAC.ideal_upper11
#proved TAC.ideal_half11
#check @TAC.ideal_half11
#print axioms TAC.ideal_half11
#print TAC.ideal_half11
#proved TAC.stopped_raw11
#check @TAC.stopped_raw11
#print axioms TAC.stopped_raw11
#print TAC.stopped_raw11
#proved TAC.raw_log11
#check @TAC.raw_log11
#print axioms TAC.raw_log11
#print TAC.raw_log11
#proved TAC.stopped_log11
#check @TAC.stopped_log11
#print axioms TAC.stopped_log11
#print TAC.stopped_log11
#proved TAC.impulse_bound
#check @TAC.impulse_bound
#print axioms TAC.impulse_bound
#print TAC.impulse_bound
#proved TAC.localized_rate
#check @TAC.localized_rate
#print axioms TAC.localized_rate
#print TAC.localized_rate
#proved TAC.rate_from_two_estimates
#check @TAC.rate_from_two_estimates
#print axioms TAC.rate_from_two_estimates
#print TAC.rate_from_two_estimates
#proved TAC.performance_from_two_estimates
#check @TAC.performance_from_two_estimates
#print axioms TAC.performance_from_two_estimates
#print TAC.performance_from_two_estimates
#proved TAC.dual11
#check @TAC.dual11
#print axioms TAC.dual11
#print TAC.dual11
#proved TAC.normal_score11
#check @TAC.normal_score11
#print axioms TAC.normal_score11
#print TAC.normal_score11
#proved TAC.joint12
#check @TAC.joint12
#print axioms TAC.joint12
#print TAC.joint12
#proved TAC.local_joint12
#check @TAC.local_joint12
#print axioms TAC.local_joint12
#print TAC.local_joint12
#proved TAC.square_threshold
#check @TAC.square_threshold
#print axioms TAC.square_threshold
#print TAC.square_threshold
#proved TAC.square_good
#check @TAC.square_good
#print axioms TAC.square_good
#print TAC.square_good
#proved TAC.joint_window
#check @TAC.joint_window
#print axioms TAC.joint_window
#print TAC.joint_window
#proved TAC.Fir.ideal_history12
#check @TAC.Fir.ideal_history12
#print axioms TAC.Fir.ideal_history12
#print TAC.Fir.ideal_history12
#proved TAC.Fir.physical_lemma_seven
#check @TAC.Fir.physical_lemma_seven
#print axioms TAC.Fir.physical_lemma_seven
#print TAC.Fir.physical_lemma_seven
#proved TAC.levels_measurable
#check @TAC.levels_measurable
#print axioms TAC.levels_measurable
#print TAC.levels_measurable
#proved TAC.levels_cover
#check @TAC.levels_cover
#print axioms TAC.levels_cover
#print TAC.levels_cover
#proved TAC.direction_energy
#check @TAC.direction_energy
#print axioms TAC.direction_energy
#print TAC.direction_energy
#proved TAC.direction_trace
#check @TAC.direction_trace
#print axioms TAC.direction_trace
#print TAC.direction_trace
#proved TAC.direction_decay
#check @TAC.direction_decay
#print axioms TAC.direction_decay
#print TAC.direction_decay
#proved TAC.window_split
#check @TAC.window_split
#print axioms TAC.window_split
#print TAC.window_split
#proved TAC.shifted_window
#check @TAC.shifted_window
#print axioms TAC.shifted_window
#print TAC.shifted_window
#proved TAC.edge_norm
#check @TAC.edge_norm
#print axioms TAC.edge_norm
#print TAC.edge_norm
#proved TAC.convolution_edges
#check @TAC.convolution_edges
#print axioms TAC.convolution_edges
#print TAC.convolution_edges
#proved TAC.lag_energy
#check @TAC.lag_energy
#print axioms TAC.lag_energy
#print TAC.lag_energy
#proved TAC.direction_bound
#check @TAC.direction_bound
#print axioms TAC.direction_bound
#print TAC.direction_bound
#proved TAC.nonzero_symbol
#check @TAC.nonzero_symbol
#print axioms TAC.nonzero_symbol
#print TAC.nonzero_symbol
#proved TAC.limit_symbol
#check @TAC.limit_symbol
#print axioms TAC.limit_symbol
#print TAC.limit_symbol
#proved TAC.small_noise
#check @TAC.small_noise
#print axioms TAC.small_noise
#print TAC.small_noise
#proved TAC.window_contradiction
#check @TAC.window_contradiction
#print axioms TAC.window_contradiction
#print TAC.window_contradiction
#proved TAC.exclude_times
#check @TAC.exclude_times
#print axioms TAC.exclude_times
#print TAC.exclude_times
#proved TAC.leverage_final
#check @TAC.leverage_final
#print axioms TAC.leverage_final
#print TAC.leverage_final
#proved TAC.performance_from_entry
#check @TAC.performance_from_entry
#print axioms TAC.performance_from_entry
#print TAC.performance_from_entry
#proved TAC.half_threshold12
#check @TAC.half_threshold12
#print axioms TAC.half_threshold12
#print TAC.half_threshold12
#proved TAC.lemma_two
#check @TAC.lemma_two
#print axioms TAC.lemma_two
#print TAC.lemma_two
#proved TAC.window_meas
#check @TAC.window_meas
#print axioms TAC.window_meas
#print TAC.window_meas
#proved TAC.localized_window
#check @TAC.localized_window
#print axioms TAC.localized_window
#print TAC.localized_window
#proved TAC.localized_rows
#check @TAC.localized_rows
#print axioms TAC.localized_rows
#print TAC.localized_rows
#proved TAC.row_bounds
#check @TAC.row_bounds
#print axioms TAC.row_bounds
#print TAC.row_bounds
#proved TAC.closed_window
#check @TAC.closed_window
#print axioms TAC.closed_window
#print TAC.closed_window
#proved TAC.clipped_square
#check @TAC.clipped_square
#print axioms TAC.clipped_square
#print TAC.clipped_square
#proved TAC.restart_square
#check @TAC.restart_square
#print axioms TAC.restart_square
#print TAC.restart_square
#proved TAC.closed_weighted_square
#check @TAC.closed_weighted_square
#print axioms TAC.closed_weighted_square
#print TAC.closed_weighted_square
#proved TAC.Blocks.schur_terms
#check @TAC.Blocks.schur_terms
#print axioms TAC.Blocks.schur_terms
#print TAC.Blocks.schur_terms
#proved TAC.Blocks.physical_lower_sum
#check @TAC.Blocks.physical_lower_sum
#print axioms TAC.Blocks.physical_lower_sum
#print TAC.Blocks.physical_lower_sum
#proved TAC.Blocks.error_square
#check @TAC.Blocks.error_square
#print axioms TAC.Blocks.error_square
#print TAC.Blocks.error_square
#proved TAC.Blocks.left_perturbation
#check @TAC.Blocks.left_perturbation
#print axioms TAC.Blocks.left_perturbation
#print TAC.Blocks.left_perturbation
#proved TAC.Blocks.right_noise
#check @TAC.Blocks.right_noise
#print axioms TAC.Blocks.right_noise
#print TAC.Blocks.right_noise
#proved TAC.Blocks.joint_pairing
#check @TAC.Blocks.joint_pairing
#print axioms TAC.Blocks.joint_pairing
#print TAC.Blocks.joint_pairing
#proved TAC.Blocks.prior_error
#check @TAC.Blocks.prior_error
#print axioms TAC.Blocks.prior_error
#print TAC.Blocks.prior_error
#proved TAC.Blocks.split_error
#check @TAC.Blocks.split_error
#print axioms TAC.Blocks.split_error
#print TAC.Blocks.split_error
#proved TAC.Blocks.feasible_scale
#check @TAC.Blocks.feasible_scale
#print axioms TAC.Blocks.feasible_scale
#print TAC.Blocks.feasible_scale
#proved TAC.Blocks.combine_error
#check @TAC.Blocks.combine_error
#print axioms TAC.Blocks.combine_error
#print TAC.Blocks.combine_error
#proved TAC.Blocks.lower_on_energy
#check @TAC.Blocks.lower_on_energy
#print axioms TAC.Blocks.lower_on_energy
#print TAC.Blocks.lower_on_energy
#proved TAC.finish9
#check @TAC.finish9
#print axioms TAC.finish9
#print TAC.finish9
#proved TAC.performance_from_arx
#check @TAC.performance_from_arx
#print axioms TAC.performance_from_arx
#print TAC.performance_from_arx
#proved TAC.MartingaleBounds.small_scalar
#check @TAC.MartingaleBounds.small_scalar
#print axioms TAC.MartingaleBounds.small_scalar
#print TAC.MartingaleBounds.small_scalar
#proved TAC.MartingaleBounds.small_euclidean
#check @TAC.MartingaleBounds.small_euclidean
#print axioms TAC.MartingaleBounds.small_euclidean
#print TAC.MartingaleBounds.small_euclidean
#proved TAC.MartingaleBounds.small_vector
#check @TAC.MartingaleBounds.small_vector
#print axioms TAC.MartingaleBounds.small_vector
#print TAC.MartingaleBounds.small_vector
#proved TAC.MartingaleBounds.stopped_high
#check @TAC.MartingaleBounds.stopped_high
#print axioms TAC.MartingaleBounds.stopped_high
#print TAC.MartingaleBounds.stopped_high
#proved TAC.Fir12.maxnormal_random
#check @TAC.Fir12.maxnormal_random
#print axioms TAC.Fir12.maxnormal_random
#print TAC.Fir12.maxnormal_random
#proved TAC.Blocks.physical_minimum
#check @TAC.Blocks.physical_minimum
#print axioms TAC.Blocks.physical_minimum
#print TAC.Blocks.physical_minimum
#proved TAC.Blocks.score_split
#check @TAC.Blocks.score_split
#print axioms TAC.Blocks.score_split
#print TAC.Blocks.score_split
#proved TAC.Blocks.isolate
#check @TAC.Blocks.isolate
#print axioms TAC.Blocks.isolate
#print TAC.Blocks.isolate
#proved TAC.perturb_energy
#check @TAC.perturb_energy
#print axioms TAC.perturb_energy
#print TAC.perturb_energy
#proved TAC.perturb_adapted
#check @TAC.perturb_adapted
#print axioms TAC.perturb_adapted
#print TAC.perturb_adapted
#proved TAC.restart_perturb
#check @TAC.restart_perturb
#print axioms TAC.restart_perturb
#print TAC.restart_perturb
#proved TAC.perturb_threshold
#check @TAC.perturb_threshold
#print axioms TAC.perturb_threshold
#print TAC.perturb_threshold
#proved TAC.perturb_projection
#check @TAC.perturb_projection
#print axioms TAC.perturb_projection
#print TAC.perturb_projection
#proved TAC.ls_rates
#check @TAC.ls_rates
#print axioms TAC.ls_rates
#print TAC.ls_rates
#proved TAC.tracking_remainder
#check @TAC.tracking_remainder
#print axioms TAC.tracking_remainder
#print TAC.tracking_remainder
#proved TAC.reduction
#check @TAC.reduction
#print axioms TAC.reduction
#print TAC.reduction
#proved TAC.Blocks.known_square
#check @TAC.Blocks.known_square
#print axioms TAC.Blocks.known_square
#print TAC.Blocks.known_square
#proved TAC.Blocks.test_square
#check @TAC.Blocks.test_square
#print axioms TAC.Blocks.test_square
#print TAC.Blocks.test_square
#proved TAC.Blocks.test_power
#check @TAC.Blocks.test_power
#print axioms TAC.Blocks.test_power
#print TAC.Blocks.test_power
#proved TAC.Blocks.test_compare
#check @TAC.Blocks.test_compare
#print axioms TAC.Blocks.test_compare
#print TAC.Blocks.test_compare
#proved TAC.uniform_noise
#check @TAC.uniform_noise
#print axioms TAC.uniform_noise
#print TAC.uniform_noise
#proved TAC.Nonexit.log_rate
#check @TAC.Nonexit.log_rate
#print axioms TAC.Nonexit.log_rate
#print TAC.Nonexit.log_rate
#proved TAC.Nonexit.bounded_leverage
#check @TAC.Nonexit.bounded_leverage
#print axioms TAC.Nonexit.bounded_leverage
#print TAC.Nonexit.bounded_leverage
#proved TAC.Nonexit.arx
#check @TAC.Nonexit.arx
#print axioms TAC.Nonexit.arx
#print TAC.Nonexit.arx
#proved TAC.Nonexit.fir
#check @TAC.Nonexit.fir
#print axioms TAC.Nonexit.fir
#print TAC.Nonexit.fir
#proved TAC.Nonexit.transfer
#check @TAC.Nonexit.transfer
#print axioms TAC.Nonexit.transfer
#print TAC.Nonexit.transfer
#proved TAC.Nonexit.bigO_set
#check @TAC.Nonexit.bigO_set
#print axioms TAC.Nonexit.bigO_set
#print TAC.Nonexit.bigO_set
#proved TAC.Nonexit.joint
#check @TAC.Nonexit.joint
#print axioms TAC.Nonexit.joint
#print TAC.Nonexit.joint
#proved TAC.Blocks.normalize_block
#check @TAC.Blocks.normalize_block
#print axioms TAC.Blocks.normalize_block
#print TAC.Blocks.normalize_block
#proved TAC.Blocks.minimize
#check @TAC.Blocks.minimize
#print axioms TAC.Blocks.minimize
#print TAC.Blocks.minimize
#proved TAC.local_score11
#check @TAC.local_score11
#print axioms TAC.local_score11
#print TAC.local_score11
#proved TAC.noise_law
#check @TAC.noise_law
#print axioms TAC.noise_law
#print TAC.noise_law
#proved TAC.NoiseLaw.lower
#check @TAC.NoiseLaw.lower
#print axioms TAC.NoiseLaw.lower
#print TAC.NoiseLaw.lower
#proved TAC.NoiseLaw.energy
#check @TAC.NoiseLaw.energy
#print axioms TAC.NoiseLaw.energy
#print TAC.NoiseLaw.energy
#proved TAC.path_direction
#check @TAC.path_direction
#print axioms TAC.path_direction
#print TAC.path_direction
#proved TAC.lemma_three
#check @TAC.lemma_three
#print axioms TAC.lemma_three
#print TAC.lemma_three
#proved TAC.general_direction
#check @TAC.general_direction
#print axioms TAC.general_direction
#print TAC.general_direction
#proved TAC.general_path_direction
#check @TAC.general_path_direction
#print axioms TAC.general_path_direction
#print TAC.general_path_direction
#proved TAC.general_selected
#check @TAC.general_selected
#print axioms TAC.general_selected
#print TAC.general_selected
#proved TAC.lemma_three_general
#check @TAC.lemma_three_general
#print axioms TAC.lemma_three_general
#print TAC.lemma_three_general
#proved TAC.clean_projection
#check @TAC.clean_projection
#print axioms TAC.clean_projection
#print TAC.clean_projection
#proved TAC.physical_budget
#check @TAC.physical_budget
#print axioms TAC.physical_budget
#print TAC.physical_budget
#proved TAC.radius11
#check @TAC.radius11
#print axioms TAC.radius11
#print TAC.radius11
#proved TAC.restrict11
#check @TAC.restrict11
#print axioms TAC.restrict11
#print TAC.restrict11
#proved TAC.arx_ideal
#check @TAC.arx_ideal
#print axioms TAC.arx_ideal
#print TAC.arx_ideal
#proved TAC.repeated_rank
#check @TAC.repeated_rank
#print axioms TAC.repeated_rank
#print TAC.repeated_rank
#proved TAC.arx_covariance
#check @TAC.arx_covariance
#print axioms TAC.arx_covariance
#print TAC.arx_covariance
#proved TAC.Blocks.raw_lower
#check @TAC.Blocks.raw_lower
#print axioms TAC.Blocks.raw_lower
#print TAC.Blocks.raw_lower
#proved TAC.remark_two12
#check @TAC.remark_two12
#print axioms TAC.remark_two12
#print TAC.remark_two12
#proved TAC.run_tail
#check @TAC.run_tail
#print axioms TAC.run_tail
#print TAC.run_tail
#proved TAC.restart_safe
#check @TAC.restart_safe
#print axioms TAC.restart_safe
#print TAC.restart_safe
#proved TAC.performance_from_stopped
#check @TAC.performance_from_stopped
#print axioms TAC.performance_from_stopped
#print TAC.performance_from_stopped
#proved TAC.restart_union
#check @TAC.restart_union
#print axioms TAC.restart_union
#print TAC.restart_union
#proved TAC.performance_from_strata
#check @TAC.performance_from_strata
#print axioms TAC.performance_from_strata
#print TAC.performance_from_strata
#proved TAC.row_order11
#check @TAC.row_order11
#print axioms TAC.row_order11
#print TAC.row_order11
#proved TAC.lag11
#check @TAC.lag11
#print axioms TAC.lag11
#print TAC.lag11
#proved TAC.decreasing_safe
#check @TAC.decreasing_safe
#print axioms TAC.decreasing_safe
#print TAC.decreasing_safe
#proved TAC.safe_from_windows
#check @TAC.safe_from_windows
#print axioms TAC.safe_from_windows
#print TAC.safe_from_windows
#proved TAC.performance_from_windows
#check @TAC.performance_from_windows
#print axioms TAC.performance_from_windows
#print TAC.performance_from_windows
#proved TAC.performance_from_finite_strata
#check @TAC.performance_from_finite_strata
#print axioms TAC.performance_from_finite_strata
#print TAC.performance_from_finite_strata
#proved TAC.safe_intersection
#check @TAC.safe_intersection
#print axioms TAC.safe_intersection
#print TAC.safe_intersection
#proved TAC.clock_bounds
#check @TAC.clock_bounds
#print axioms TAC.clock_bounds
#print TAC.clock_bounds
#proved TAC.scale_lower
#check @TAC.scale_lower
#print axioms TAC.scale_lower
#print TAC.scale_lower
#proved TAC.second_half
#check @TAC.second_half
#print axioms TAC.second_half
#print TAC.second_half
#proved TAC.half_uniform
#check @TAC.half_uniform
#print axioms TAC.half_uniform
#print TAC.half_uniform
#proved TAC.mask11
#check @TAC.mask11
#print axioms TAC.mask11
#print TAC.mask11
#proved TAC.restart_score11
#check @TAC.restart_score11
#print axioms TAC.restart_score11
#print TAC.restart_score11
#proved TAC.Blocks.physical_lower
#check @TAC.Blocks.physical_lower
#print axioms TAC.Blocks.physical_lower
#print TAC.Blocks.physical_lower
#proved TAC.uniform_exception
#check @TAC.uniform_exception
#print axioms TAC.uniform_exception
#print TAC.uniform_exception
#proved TAC.score_all
#check @TAC.score_all
#print axioms TAC.score_all
#print TAC.score_all
#proved TAC.score_before
#check @TAC.score_before
#print axioms TAC.score_before
#print TAC.score_before
#proved TAC.score_new
#check @TAC.score_new
#print axioms TAC.score_new
#print TAC.score_new
#proved TAC.score_clock
#check @TAC.score_clock
#print axioms TAC.score_clock
#print TAC.score_clock
#proved TAC.logSq_sublinear
#check @TAC.logSq_sublinear
#print axioms TAC.logSq_sublinear
#print TAC.logSq_sublinear
#proved TAC.logSq_diverges
#check @TAC.logSq_diverges
#print axioms TAC.logSq_diverges
#print TAC.logSq_diverges
#proved TAC.levy_excludes_entry
#check @TAC.levy_excludes_entry
#print axioms TAC.levy_excludes_entry
#print TAC.levy_excludes_entry
#proved TAC.direction_elimination
#check @TAC.direction_elimination
#print axioms TAC.direction_elimination
#print TAC.direction_elimination
#proved TAC.circle_contradiction
#check @TAC.circle_contradiction
#print axioms TAC.circle_contradiction
#print TAC.circle_contradiction
#proved TAC.dilation
#check @TAC.dilation
#print axioms TAC.dilation
#print TAC.dilation
#proved TAC.radius_transfer
#check @TAC.radius_transfer
#print axioms TAC.radius_transfer
#print TAC.radius_transfer
#proved TAC.leverage_lower
#check @TAC.leverage_lower
#print axioms TAC.leverage_lower
#print TAC.leverage_lower
#proved TAC.minimal_projection
#check @TAC.minimal_projection
#print axioms TAC.minimal_projection
#print TAC.minimal_projection
#proved TAC.maximizing_times
#check @TAC.maximizing_times
#print axioms TAC.maximizing_times
#print TAC.maximizing_times
#proved TAC.sharp12
#check @TAC.sharp12
#print axioms TAC.sharp12
#print TAC.sharp12
#proved TAC.small_subsequence
#check @TAC.small_subsequence
#print axioms TAC.small_subsequence
#print TAC.small_subsequence
#proved TAC.spectral_control
#check @TAC.spectral_control
#print axioms TAC.spectral_control
#print TAC.spectral_control
#proved TAC.split12
#check @TAC.split12
#print axioms TAC.split12
#print TAC.split12
#proved TAC.Arx.bv_bound
#check @TAC.Arx.bv_bound
#print axioms TAC.Arx.bv_bound
#print TAC.Arx.bv_bound
#proved TAC.Arx.injective_symbol
#check @TAC.Arx.injective_symbol
#print axioms TAC.Arx.injective_symbol
#print TAC.Arx.injective_symbol
#proved TAC.Arx.norm_equiv
#check @TAC.Arx.norm_equiv
#print axioms TAC.Arx.norm_equiv
#print TAC.Arx.norm_equiv
#proved TAC.Arx.gain_range
#check @TAC.Arx.gain_range
#print axioms TAC.Arx.gain_range
#print TAC.Arx.gain_range
#proved TAC.Arx.physical_gram
#check @TAC.Arx.physical_gram
#print axioms TAC.Arx.physical_gram
#print TAC.Arx.physical_gram
#proved TAC.Stopped.increment
#check @TAC.Stopped.increment
#print axioms TAC.Stopped.increment
#print TAC.Stopped.increment
#proved TAC.Stopped.compare
#check @TAC.Stopped.compare
#print axioms TAC.Stopped.compare
#print TAC.Stopped.compare
#proved TAC.Stopped.safea
#check @TAC.Stopped.safea
#print axioms TAC.Stopped.safea
#print TAC.Stopped.safea
#proved TAC.Stopped.safeb
#check @TAC.Stopped.safeb
#print axioms TAC.Stopped.safeb
#print TAC.Stopped.safeb
#proved TAC.Stopped.simultaneous
#check @TAC.Stopped.simultaneous
#print axioms TAC.Stopped.simultaneous
#print TAC.Stopped.simultaneous
#proved TAC.stratum11
#check @TAC.stratum11
#print axioms TAC.stratum11
#print TAC.stratum11
#proved TAC.sum11
#check @TAC.sum11
#print axioms TAC.sum11
#print TAC.sum11
#proved TAC.symbol_bound
#check @TAC.symbol_bound
#print axioms TAC.symbol_bound
#print TAC.symbol_bound
#proved TAC.prefix_decay
#check @TAC.prefix_decay
#print axioms TAC.prefix_decay
#print TAC.prefix_decay
#proved TAC.projected_decay
#check @TAC.projected_decay
#print axioms TAC.projected_decay
#print TAC.projected_decay
#proved TAC.Blocks.pointwise_lower
#check @TAC.Blocks.pointwise_lower
#print axioms TAC.Blocks.pointwise_lower
#print TAC.Blocks.pointwise_lower
#proved TAC.unit_test11
#check @TAC.unit_test11
#print axioms TAC.unit_test11
#print TAC.unit_test11
#proved TAC.test_energy11
#check @TAC.test_energy11
#print axioms TAC.test_energy11
#print TAC.test_energy11
#proved TAC.Blocks.noise_lift
#check @TAC.Blocks.noise_lift
#print axioms TAC.Blocks.noise_lift
#print TAC.Blocks.noise_lift
#proved TAC.Blocks.test_bound
#check @TAC.Blocks.test_bound
#print axioms TAC.Blocks.test_bound
#print TAC.Blocks.test_bound
#proved TAC.Blocks.physical_normal
#check @TAC.Blocks.physical_normal
#print axioms TAC.Blocks.physical_normal
#print TAC.Blocks.physical_normal
#proved TAC.theta_identity
#check @TAC.theta_identity
#print axioms TAC.theta_identity
#print TAC.theta_identity
#proved TAC.projection_sum
#check @TAC.projection_sum
#print axioms TAC.projection_sum
#print TAC.projection_sum
#proved TAC.theta_scale
#check @TAC.theta_scale
#print axioms TAC.theta_scale
#print TAC.theta_scale
#proved TAC.symbol_limit
#check @TAC.symbol_limit
#print axioms TAC.symbol_limit
#print TAC.symbol_limit
#proved TAC.input_limit
#check @TAC.input_limit
#print axioms TAC.input_limit
#print TAC.input_limit
#proved TAC.symbol_degree
#check @TAC.symbol_degree
#print axioms TAC.symbol_degree
#print TAC.symbol_degree
#proved TAC.symbol_survives
#check @TAC.symbol_survives
#print axioms TAC.symbol_survives
#print TAC.symbol_survives
#proved TAC.prefix_transfer12
#check @TAC.prefix_transfer12
#print axioms TAC.prefix_transfer12
#print TAC.prefix_transfer12
#proved TAC.energy_transfer12
#check @TAC.energy_transfer12
#print axioms TAC.energy_transfer12
#print TAC.energy_transfer12
#proved TAC.sum_transfer12
#check @TAC.sum_transfer12
#print axioms TAC.sum_transfer12
#print TAC.sum_transfer12
#proved TAC.gram_transfer12
#check @TAC.gram_transfer12
#print axioms TAC.gram_transfer12
#print TAC.gram_transfer12
#proved TAC.Blocks.mass_measurable
#check @TAC.Blocks.mass_measurable
#print axioms TAC.Blocks.mass_measurable
#print TAC.Blocks.mass_measurable
#proved TAC.Blocks.localized_mass
#check @TAC.Blocks.localized_mass
#print axioms TAC.Blocks.localized_mass
#print TAC.Blocks.localized_mass
#proved TAC.two_scores11
#check @TAC.two_scores11
#print axioms TAC.two_scores11
#print TAC.two_scores11
#proved GramCov.LinearMartingale.linear_martingale_tail12
#check @GramCov.LinearMartingale.linear_martingale_tail12
#print axioms GramCov.LinearMartingale.linear_martingale_tail12
#print GramCov.LinearMartingale.linear_martingale_tail12
#proved GramCov.BlockLower.positive_drift_block_tail12
#check @GramCov.BlockLower.positive_drift_block_tail12
#print axioms GramCov.BlockLower.positive_drift_block_tail12
#print GramCov.BlockLower.positive_drift_block_tail12
#proved GramCov.BlockLower.positive_drift_smaller_initial_tail12
#check @GramCov.BlockLower.positive_drift_smaller_initial_tail12
#print axioms GramCov.BlockLower.positive_drift_smaller_initial_tail12
#print GramCov.BlockLower.positive_drift_smaller_initial_tail12
#proved GramCov.BlockLower.positive_drift_initial_high_probability12
#check @GramCov.BlockLower.positive_drift_initial_high_probability12
#print axioms GramCov.BlockLower.positive_drift_initial_high_probability12
#print GramCov.BlockLower.positive_drift_initial_high_probability12
#proved TAC.Blocks.lower12
#check @TAC.Blocks.lower12
#print axioms TAC.Blocks.lower12
#print TAC.Blocks.lower12
#proved TAC.Blocks.stopped_lower12
#check @TAC.Blocks.stopped_lower12
#print axioms TAC.Blocks.stopped_lower12
#print TAC.Blocks.stopped_lower12
#proved TAC.Blocks.pointwise_lower12
#check @TAC.Blocks.pointwise_lower12
#print axioms TAC.Blocks.pointwise_lower12
#print TAC.Blocks.pointwise_lower12
#proved TAC.Blocks.physical_lower12
#check @TAC.Blocks.physical_lower12
#print axioms TAC.Blocks.physical_lower12
#print TAC.Blocks.physical_lower12
#proved TAC.Blocks.raw_lower12
#check @TAC.Blocks.raw_lower12
#print axioms TAC.Blocks.raw_lower12
#print TAC.Blocks.raw_lower12
#proved TAC.Blocks.localized_mass12
#check @TAC.Blocks.localized_mass12
#print axioms TAC.Blocks.localized_mass12
#print TAC.Blocks.localized_mass12
#proved TAC.joint_test12
#check @TAC.joint_test12
#print axioms TAC.joint_test12
#print TAC.joint_test12
#proved TAC.restart_score12
#check @TAC.restart_score12
#print axioms TAC.restart_score12
#print TAC.restart_score12
#proved TAC.local_score12
#check @TAC.local_score12
#print axioms TAC.local_score12
#print TAC.local_score12
#proved TAC.restart_perturb12
#check @TAC.restart_perturb12
#print axioms TAC.restart_perturb12
#print TAC.restart_perturb12
#proved TAC.two_scores12
#check @TAC.two_scores12
#print axioms TAC.two_scores12
#print TAC.two_scores12
#proved TAC.joint_uniform12
#check @TAC.joint_uniform12
#print axioms TAC.joint_uniform12
#print TAC.joint_uniform12
#proved TAC.arx_uniform12
#check @TAC.arx_uniform12
#print axioms TAC.arx_uniform12
#print TAC.arx_uniform12
#proved TAC.lemma_two_uniform
#check @TAC.lemma_two_uniform
#print axioms TAC.lemma_two_uniform
#print TAC.lemma_two_uniform
#proved TAC.Arx.frozen_step
#check @TAC.Arx.frozen_step
#print axioms TAC.Arx.frozen_step
#print TAC.Arx.frozen_step
#proved TAC.Arx.frozen_error
#check @TAC.Arx.frozen_error
#print axioms TAC.Arx.frozen_error
#print TAC.Arx.frozen_error
#proved TAC.Arx.row_upper
#check @TAC.Arx.row_upper
#print axioms TAC.Arx.row_upper
#print TAC.Arx.row_upper
#proved TAC.Arx.visits
#check @TAC.Arx.visits
#print axioms TAC.Arx.visits
#print TAC.Arx.visits
#proved TAC.Arx.frozen_upper
#check @TAC.Arx.frozen_upper
#print axioms TAC.Arx.frozen_upper
#print TAC.Arx.frozen_upper
#proved TAC.Arx.ideal_filter
#check @TAC.Arx.ideal_filter
#print axioms TAC.Arx.ideal_filter
#print TAC.Arx.ideal_filter
#proved TAC.Arx.recover_ideal
#check @TAC.Arx.recover_ideal
#print axioms TAC.Arx.recover_ideal
#print TAC.Arx.recover_ideal
#proved TAC.Arx.compare_physical
#check @TAC.Arx.compare_physical
#print axioms TAC.Arx.compare_physical
#print TAC.Arx.compare_physical
#proved TAC.vector_unbounded
#check @TAC.vector_unbounded
#print axioms TAC.vector_unbounded
#print TAC.vector_unbounded
#proved TAC.joint_mixed
#check @TAC.joint_mixed
#print axioms TAC.joint_mixed
#print TAC.joint_mixed
#proved TAC.weighted11
#check @TAC.weighted11
#print axioms TAC.weighted11
#print TAC.weighted11
#proved TAC.window_lower
#check @TAC.window_lower
#print axioms TAC.window_lower
#print TAC.window_lower
#proved TAC.window_filter
#check @TAC.window_filter
#print axioms TAC.window_filter
#print TAC.window_filter
#proved TAC.window_noise
#check @TAC.window_noise
#print axioms TAC.window_noise
#print TAC.window_noise
#proved TAC.affine_window
#check @TAC.affine_window
#print axioms TAC.affine_window
#print TAC.affine_window
#proved TAC.row_predictable
#check @TAC.row_predictable
#print axioms TAC.row_predictable
#print TAC.row_predictable
#proved TAC.physical_window
#check @TAC.physical_window
#print axioms TAC.physical_window
#print TAC.physical_window
#proved TAC.window_scalar
#check @TAC.window_scalar
#print axioms TAC.window_scalar
#print TAC.window_scalar
#proved TAC.small_before
#check @TAC.small_before
#print axioms TAC.small_before
#print TAC.small_before
#proved TAC.stopped_window
#check @TAC.stopped_window
#print axioms TAC.stopped_window
#print TAC.stopped_window
#proved TAC.padded_filter
#check @TAC.padded_filter
#print axioms TAC.padded_filter
#print TAC.padded_filter
#proved TAC.reverse_window
#check @TAC.reverse_window
#print axioms TAC.reverse_window
#print TAC.reverse_window
#proved TAC.window_noise_bound
#check @TAC.window_noise_bound
#print axioms TAC.window_noise_bound
#print TAC.window_noise_bound
#proved TAC.plant_direction_bound
#check @TAC.plant_direction_bound
#print axioms TAC.plant_direction_bound
#print TAC.plant_direction_bound
#proved Paper002.Moment.GuoBurstsFinal.original_bursts_local
#check @Paper002.Moment.GuoBurstsFinal.original_bursts_local
#print axioms Paper002.Moment.GuoBurstsFinal.original_bursts_local
#print Paper002.Moment.GuoBurstsFinal.original_bursts_local
#proved GramCov.source_outer_comparison_constants_local
#check @GramCov.source_outer_comparison_constants_local
#print axioms GramCov.source_outer_comparison_constants_local
#print GramCov.source_outer_comparison_constants_local
#proved Paper002.Moment.GrowthApplication.original_growth
#check @Paper002.Moment.GrowthApplication.original_growth
#print axioms Paper002.Moment.GrowthApplication.original_growth
#print Paper002.Moment.GrowthApplication.original_growth
#proved Paper002.Moment.SourceApplication.original_fir_maximal
#check @Paper002.Moment.SourceApplication.original_fir_maximal
#print axioms Paper002.Moment.SourceApplication.original_fir_maximal
#print Paper002.Moment.SourceApplication.original_fir_maximal
#proved Paper002.Moment.FirStoppedScore.fir_bounded_with_accepted_guo_local
#check @Paper002.Moment.FirStoppedScore.fir_bounded_with_accepted_guo_local
#print axioms Paper002.Moment.FirStoppedScore.fir_bounded_with_accepted_guo_local
#print Paper002.Moment.FirStoppedScore.fir_bounded_with_accepted_guo_local
#proved GramCov.NoiseSquare.paper_noise_square_strong_law
#check @GramCov.NoiseSquare.paper_noise_square_strong_law
#print axioms GramCov.NoiseSquare.paper_noise_square_strong_law
#print GramCov.NoiseSquare.paper_noise_square_strong_law
#proved Paper002.Moment.EndpointFinal.original_guo_applicability_local
#check @Paper002.Moment.EndpointFinal.original_guo_applicability_local
#print axioms Paper002.Moment.EndpointFinal.original_guo_applicability_local
#print Paper002.Moment.EndpointFinal.original_guo_applicability_local
#proved GramCov.ZeroReference.actual_example_complete
#check @GramCov.ZeroReference.actual_example_complete
#print axioms GramCov.ZeroReference.actual_example_complete
#print GramCov.ZeroReference.actual_example_complete
#proved Paper002.Moment.LeverageAll.original_leverage_all_exponents
#check @Paper002.Moment.LeverageAll.original_leverage_all_exponents
#print axioms Paper002.Moment.LeverageAll.original_leverage_all_exponents
#print Paper002.Moment.LeverageAll.original_leverage_all_exponents
#proved GramCov.source_matrixmax_random_strict_tail
#check @GramCov.source_matrixmax_random_strict_tail
#print axioms GramCov.source_matrixmax_random_strict_tail
#print GramCov.source_matrixmax_random_strict_tail
#proved GramCov.source_martingale_bounds
#check @GramCov.source_martingale_bounds
#print axioms GramCov.source_martingale_bounds
#print GramCov.source_martingale_bounds
#proved GramCov.source_performance_reduction
#check @GramCov.source_performance_reduction
#print axioms GramCov.source_performance_reduction
#print GramCov.source_performance_reduction
#proved GramCov.LocalEnergy.source_local_energy_on_initial_event
#check @GramCov.LocalEnergy.source_local_energy_on_initial_event
#print axioms GramCov.LocalEnergy.source_local_energy_on_initial_event
#print GramCov.LocalEnergy.source_local_energy_on_initial_event
#proved Paper002.Moment.BurstWindow.actual_kernel_filter_and_full_homogeneous
#check @Paper002.Moment.BurstWindow.actual_kernel_filter_and_full_homogeneous
#print axioms Paper002.Moment.BurstWindow.actual_kernel_filter_and_full_homogeneous
#print Paper002.Moment.BurstWindow.actual_kernel_filter_and_full_homogeneous
#proved Paper002.Moment.BurstWindow.source_burstinfo_complete_local
#check @Paper002.Moment.BurstWindow.source_burstinfo_complete_local
#print axioms Paper002.Moment.BurstWindow.source_burstinfo_complete_local
#print Paper002.Moment.BurstWindow.source_burstinfo_complete_local
#proved GramCov.RecordMeasure.source_original_coordinate_structure
#check @GramCov.RecordMeasure.source_original_coordinate_structure
#print axioms GramCov.RecordMeasure.source_original_coordinate_structure
#print GramCov.RecordMeasure.source_original_coordinate_structure
#proved GramCov.RecordMeasure.source_polynomial_vector_filter_gram
#check @GramCov.RecordMeasure.source_polynomial_vector_filter_gram
#print axioms GramCov.RecordMeasure.source_polynomial_vector_filter_gram
#print GramCov.RecordMeasure.source_polynomial_vector_filter_gram
#proved GramCov.RecordMeasure.source_regressor_decomposition_complete
#check @GramCov.RecordMeasure.source_regressor_decomposition_complete
#print axioms GramCov.RecordMeasure.source_regressor_decomposition_complete
#print GramCov.RecordMeasure.source_regressor_decomposition_complete
#proved GramCov.LocalEnergy.source_annihilator_complete_local
#check @GramCov.LocalEnergy.source_annihilator_complete_local
#print axioms GramCov.LocalEnergy.source_annihilator_complete_local
#print GramCov.LocalEnergy.source_annihilator_complete_local
#proved GramCov.RecordMeasure.original_inverse_with_restart_bounds
#check @GramCov.RecordMeasure.original_inverse_with_restart_bounds
#print axioms GramCov.RecordMeasure.original_inverse_with_restart_bounds
#print GramCov.RecordMeasure.original_inverse_with_restart_bounds
#proved GramCov.RecordMeasure.source_global_record_b3_probability_with_record_constant_local
#check @GramCov.RecordMeasure.source_global_record_b3_probability_with_record_constant_local
#print axioms GramCov.RecordMeasure.source_global_record_b3_probability_with_record_constant_local
#print GramCov.RecordMeasure.source_global_record_b3_probability_with_record_constant_local
#proved GramCov.RecordMeasure.source_original_nonexit_complete_local
#check @GramCov.RecordMeasure.source_original_nonexit_complete_local
#print axioms GramCov.RecordMeasure.source_original_nonexit_complete_local
#print GramCov.RecordMeasure.source_original_nonexit_complete_local
#proved GramCov.FrozenDerivative.source_frozen_derivative_complete
#check @GramCov.FrozenDerivative.source_frozen_derivative_complete
#print axioms GramCov.FrozenDerivative.source_frozen_derivative_complete
#print GramCov.FrozenDerivative.source_frozen_derivative_complete
#proved GramCov.RecordMeasure.source_record_representation_complete
#check @GramCov.RecordMeasure.source_record_representation_complete
#print axioms GramCov.RecordMeasure.source_record_representation_complete
#print GramCov.RecordMeasure.source_record_representation_complete
#proved GramCov.Defined.source_defined_adapted_complete
#check @GramCov.Defined.source_defined_adapted_complete
#print axioms GramCov.Defined.source_defined_adapted_complete
#print GramCov.Defined.source_defined_adapted_complete
#proved GramCov.StableEstimates.source_stable_system_estimates
#check @GramCov.StableEstimates.source_stable_system_estimates
#print axioms GramCov.StableEstimates.source_stable_system_estimates
#print GramCov.StableEstimates.source_stable_system_estimates
#proved GramCov.LocalEnergy.source_original_reference_and_gain
#check @GramCov.LocalEnergy.source_original_reference_and_gain
#print axioms GramCov.LocalEnergy.source_original_reference_and_gain
#print GramCov.LocalEnergy.source_original_reference_and_gain
#proved GramCov.FirCooling.source_original_fir_cooling_and_budget_local
#check @GramCov.FirCooling.source_original_fir_cooling_and_budget_local
#print axioms GramCov.FirCooling.source_original_fir_cooling_and_budget_local
#print GramCov.FirCooling.source_original_fir_cooling_and_budget_local
#proved GramCov.GlobalActual.source_original_main_performance_local
#check @GramCov.GlobalActual.source_original_main_performance_local
#print axioms GramCov.GlobalActual.source_original_main_performance_local
#print GramCov.GlobalActual.source_original_main_performance_local
#proved GramCov.GlobalActual.source_original_transition_probability_local
#check @GramCov.GlobalActual.source_original_transition_probability_local
#print axioms GramCov.GlobalActual.source_original_transition_probability_local
#print GramCov.GlobalActual.source_original_transition_probability_local
#proved GramCov.TrackingEquivalence.source_original_tracking_equivalences
#check @GramCov.TrackingEquivalence.source_original_tracking_equivalences
#print axioms GramCov.TrackingEquivalence.source_original_tracking_equivalences
#print GramCov.TrackingEquivalence.source_original_tracking_equivalences
#proved Paper002.closed_normal_equation
#check @Paper002.closed_normal_equation
#print axioms Paper002.closed_normal_equation
#print Paper002.closed_normal_equation
#proved Paper002.closed_energy_identity
#check @Paper002.closed_energy_identity
#print axioms Paper002.closed_energy_identity
#print Paper002.closed_energy_identity
#proved Paper002.closed_ce
#check @Paper002.closed_ce
#print axioms Paper002.closed_ce
#print Paper002.closed_ce
#proved Paper002.closed_residual_adapted
#check @Paper002.closed_residual_adapted
#print axioms Paper002.closed_residual_adapted
#print Paper002.closed_residual_adapted
#proved Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law
#check @Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law
#print axioms Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law
#print Paper002.Moment.GenuineNoise.genuine_noise_square_strong_law
#proved GramCov.LiteratureGuo.guo_regularized_bounds
#check @GramCov.LiteratureGuo.guo_regularized_bounds
#print axioms GramCov.LiteratureGuo.guo_regularized_bounds
#print GramCov.LiteratureGuo.guo_regularized_bounds
#proved GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound
#check @GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound
#print axioms GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound
#print GramCov.LiteratureMatrixStopping.normalized_matrix_lower_bound
#proved TAC.MartingaleBounds.fixedscore_uniform
#check @TAC.MartingaleBounds.fixedscore_uniform
#print axioms TAC.MartingaleBounds.fixedscore_uniform
#print TAC.MartingaleBounds.fixedscore_uniform
#proved TAC.Delayed.gramtail_uniform
#check @TAC.Delayed.gramtail_uniform
#print axioms TAC.Delayed.gramtail_uniform
#print TAC.Delayed.gramtail_uniform
#proved TAC.Fir12.maxnormal_uniform
#check @TAC.Fir12.maxnormal_uniform
#print axioms TAC.Fir12.maxnormal_uniform
#print TAC.Fir12.maxnormal_uniform
#proved TAC.Fir12.maxnormal_random_uniform
#check @TAC.Fir12.maxnormal_random_uniform
#print axioms TAC.Fir12.maxnormal_random_uniform
#print TAC.Fir12.maxnormal_random_uniform
#proved TAC.Fir12.appendixB_uniform
#check @TAC.Fir12.appendixB_uniform
#print axioms TAC.Fir12.appendixB_uniform
#print TAC.Fir12.appendixB_uniform
#proved TAC.Fir12.physical_maxnormal
#check @TAC.Fir12.physical_maxnormal
#print axioms TAC.Fir12.physical_maxnormal
#print TAC.Fir12.physical_maxnormal
#proved TAC.Fir12.sharpLocal
#check @TAC.Fir12.sharpLocal
#print axioms TAC.Fir12.sharpLocal
#print TAC.Fir12.sharpLocal
#proved TAC.Fir12.sharpFixed
#check @TAC.Fir12.sharpFixed
#print axioms TAC.Fir12.sharpFixed
#print TAC.Fir12.sharpFixed
#proved TAC.manuscriptUpdate
#check @TAC.manuscriptUpdate
#print axioms TAC.manuscriptUpdate
#print TAC.manuscriptUpdate
