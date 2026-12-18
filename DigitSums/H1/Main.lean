import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.Defs
import DigitSums.H1.HeightReduced
import DigitSums.H1.VaughanMu
import DigitSums.H1.VaughanLambda
import DigitSums.H1.LiouvilleSquares
import DigitSums.H1.CrtPair
import DigitSums.H1.GcdLcm
import DigitSums.H1.GcdOfGcds
import DigitSums.H1.RamanujanFormula
import DigitSums.H1.RamanujanTotient
import DigitSums.H1.RamanujanSigma
import DigitSums.H1.RamanujanGcd
import DigitSums.H1.ProgressionProjection
import DigitSums.H1.ProjectionAbs
import DigitSums.H1.PlExpansion
import DigitSums.H1.PlBound
import DigitSums.H1.P2Subpower
import DigitSums.H1.RepeatedDirections
import DigitSums.H1.HighGcdPairs
import DigitSums.H1.CoprimeIndicator
import DigitSums.H1.AdditiveOrthogonality
import DigitSums.H1.HolderTwo
import DigitSums.H1.GcdSum
import DigitSums.H1.GcdMul
import DigitSums.H1.Step4Bound
import DigitSums.H1.FejerMajorant
import DigitSums.H1.Sawtooth4
import DigitSums.H1.GSeries
import DigitSums.H1.ProgressionSplit
import DigitSums.H1.PrimesInRange
import DigitSums.H1.TotientOverN
import DigitSums.H1.DenomDifference
import DigitSums.H1.FourierMass
import DigitSums.H1.RecurrenceLinear
import DigitSums.H1.RecurrenceQuadratic
import DigitSums.H1.JointRecurrence
import DigitSums.H1.DiophantineMean
import DigitSums.H1.TwoFactorMean
import DigitSums.H1.FreeFactor
import DigitSums.H1.TwoLongFactors
import DigitSums.H1.TypeIIDefs
import DigitSums.H1.PerronKernel
import DigitSums.H1.PerronReduction
import DigitSums.H1.Step2Group
import DigitSums.H1.FejerCS
import DigitSums.H1.TauSixMean
import DigitSums.H1.Step4Square
import DigitSums.H1.TypeIIAssembly
import DigitSums.H1.LandauPhi
import DigitSums.H1.SelbergAP
import DigitSums.H1.LargeSieve
import DigitSums.H1.WeightedALS
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.MuLambdaReduction
import DigitSums.H1.PieceR
import DigitSums.H1.PieceA1
import DigitSums.H1.PieceA2
import DigitSums.H1.PieceA3
import DigitSums.H1.MuLambdaAssembly
import DigitSums.H1.QuarterD3
import DigitSums.H1.DivisorMass
import DigitSums.H1.SquaredMass
import DigitSums.H1.FibreQ5
import DigitSums.H1.SelectedSecondMoment
import DigitSums.H1.LinearFormFibre
import DigitSums.H1.DivisorFourier
import DigitSums.H1.IntervalFourier
import DigitSums.H1.BoundedCoeffs
import DigitSums.H1.LowerBlock
import DigitSums.H1.SquareDiscard
import DigitSums.H1.LogFreeFactor
import DigitSums.H1.PrimeTransfer
import DigitSums.H1.MsumTrivial
import DigitSums.H1.PeriodCount
import DigitSums.H1.TernaryFromQ2
import DigitSums.H1.Q2Statement
import DigitSums.H1.Q2Bridge
import DigitSums.H1.Q2Frequencies
import DigitSums.H1.FourDivLcm
import DigitSums.H1.FourDivZero
import DigitSums.H1.FourDivStruct
import DigitSums.H1.FourDivNoZero
import DigitSums.H1.FourDivisor
import DigitSums.H1.Q2SmallDen
import DigitSums.H1.Q2SmallMass
import DigitSums.H1.Q2Diagonal
import DigitSums.H1.Q2Cutoff
import DigitSums.H1.RedMDefs
import DigitSums.H1.RedMParseval
import DigitSums.H1.RedMZeroMode
import DigitSums.H1.RedMComplete
import DigitSums.H1.RedMDispersion
import DigitSums.H1.RedMSmallCond
import DigitSums.H1.RedMB4
import DigitSums.H1.TypeIMass
import DigitSums.H1.TypeIProdMeasure
import DigitSums.H1.TypeIRestriction
import DigitSums.H1.TypeIWalsh
import DigitSums.H1.Q2Poisson
import DigitSums.H1.Q2Assembly
import DigitSums.H1.RedMDivSum
import DigitSums.H1.RedMSqDiscard
import DigitSums.H1.RedMPerronSep
import DigitSums.H1.RedMCauchyY
import DigitSums.H1.RedMCutoffDecay
import DigitSums.H1.RedMTrivialG
import DigitSums.H1.RedMZeroLift
import DigitSums.H1.TypeIBoxCube
import DigitSums.H1.TypeIBoxNorm
import DigitSums.H1.TypeIECCarry
import DigitSums.H1.TypeIECSites
import DigitSums.H1.TypeIECLanes
import DigitSums.H1.TypeIECChain
import DigitSums.H1.TypeIECPhase
import DigitSums.H1.TypeIECVertex
import DigitSums.H1.TypeIECComp
import DigitSums.H1.TypeIECCond
import DigitSums.H1.TypeIECCube
import DigitSums.H1.TypeIEC

/-!
# H1 assembly and audit (run Q8148)

`Spec.lean` is imported unchanged. This file records every proved node theorem: its exact
signature (`#check`, to audit that no variable was auto-bound; autoImplicit is on in this project)
and `#print axioms`. The five Spec theorems themselves stay `sorry` in the frozen Spec.lean;
a Spec statement counts as CLOSED when a theorem of type `Spec.<name>Statement` below has axioms
[propext, Classical.choice, Quot.sound] only.
-/

namespace DigitSums.H1

#check @heightReduced
#check @vaughanMu
#check @vaughanLambda
#check @liouville_eq_sum
#check @crtPair_exists
#check @crtPair_class
#check @gcd_sub_lcm
#check @gcd_gcds
#check @ramanujan_eq
#check @ramanujan_norm_le_totient
#check @ramanujan_norm_le_sigma
#check @ramanujan_norm_le_gcd
#check @projHigh_progression
#check @progressionProj_norm_le
#check @Pl_expand
#check @Pl_norm_le
#check @Pl_subpower
#check @fixed_direction_bound
#check @repeated_directions_bound
#check @high_gcd_pairs
#check @coprime_indicator_fourier
#check @additive_orthogonality
#check @holder_two
#check @gcd_sum_dyadic
#check @gcd_mul_le
#check @step4_bound
#check @fejer_majorant
#check @sawtooth_fourth
#check @gseries_summable
#check @split_nonunit_le_one
#check @split_nonunit_zero
#check @primes_in_range
#check @totient_div_eq
#check @den_sub_dvd_lcm
#check @diff_preimages_le
#check @fourier_mass_upper
#check @farey_mass_lower
#check @rec_linear
#check @rec_quadratic
#check @joint_recurrence
#check @diophantine_mean
#check @two_factor_mean
#check @free_factor
#check @two_long_factors
#check @perron_kernel
#check @perron_reduction
#check @step2_group
#check @fejer_cs
#check @tau6_mean
#check @gcd_harmonic
#check @step4_square
#check @typeII_proved
#check @landau_dyadic
#check @selberg_ap
#check @large_sieve
#check @w_als
#check @muLambda_of_pieces
#check @pieceR
#check @pieceA1
#check @pieceA2
#check @pieceA3
#check @muLambdaHalf_proved
#check @quarter_d3
#check @divisor_coeff_bound
#check @pair_mass_bound
#check @squared_mass
#check @fibre_q5
#check @selected_second_moment
#check @linear_form_fibre
#check @divisor_fourier
#check @interval_fourier
#check @free_factor_B
#check @two_long_factors_B
#check @lower_block
#check @square_discard
#check @log_free_factor
#check @prime_transfer
#check @msum_trivial
#check @period_count
#check @ternary_of_core
#check @d3_bound
#check @sumsq_split
#check @large_total
#check @small_total
#check @core_of_Q2
#check @ternary_of_Q2
#check @Q2Statement
#check @Q2Prop_of_statement
#check @ternary_of_Q2Statement
#check @q2_freq_expand
#check @cFreq_bound
#check @pair_coeff_le
#check @lcm_sum_subpower
#check @lcm_strip_subpower
#check @zero_case_card
#check @q4_dvd
#check @denom_count
#check @nz_total
#check @four_divisor_split
#check @four_divisor_count

/-- Spec 2 (`typeII`) CLOSED. -/
theorem typeII_closed : Spec.typeIIStatement := typeII_proved

/-- Spec 3 (`muLambdaHalf`) CLOSED. -/
theorem muLambdaHalf_closed : Spec.muLambdaHalfStatement := muLambdaHalf_proved

#print axioms heightReduced
#print axioms vaughanMu
#print axioms vaughanLambda
#print axioms liouville_eq_sum
#print axioms crtPair_exists
#print axioms crtPair_class
#print axioms gcd_sub_lcm
#print axioms gcd_gcds
#print axioms ramanujan_eq
#print axioms ramanujan_norm_le_totient
#print axioms ramanujan_norm_le_sigma
#print axioms ramanujan_norm_le_gcd
#print axioms projHigh_progression
#print axioms progressionProj_norm_le
#print axioms Pl_expand
#print axioms Pl_norm_le
#print axioms Pl_subpower
#print axioms fixed_direction_bound
#print axioms repeated_directions_bound
#print axioms high_gcd_pairs
#print axioms coprime_indicator_fourier
#print axioms additive_orthogonality
#print axioms holder_two
#print axioms gcd_sum_dyadic
#print axioms gcd_mul_le
#print axioms ternary_of_core
#print axioms d3_bound
#print axioms sumsq_split
#print axioms large_total
#print axioms small_total
#print axioms core_of_Q2
#print axioms ternary_of_Q2
#print axioms Q2Statement
#print axioms Q2Prop_of_statement
#print axioms ternary_of_Q2Statement
#print axioms q2_freq_expand
#print axioms cFreq_bound
#print axioms pair_coeff_le
#print axioms lcm_sum_subpower
#print axioms lcm_strip_subpower
#print axioms zero_case_card
#print axioms q4_dvd
#print axioms denom_count
#print axioms nz_total
#print axioms four_divisor_split
#print axioms four_divisor_count
#print axioms step4_bound
#print axioms fejer_majorant
#print axioms sawtooth_fourth
#print axioms gseries_summable
#print axioms split_nonunit_le_one
#print axioms split_nonunit_zero
#print axioms primes_in_range
#print axioms totient_div_eq
#print axioms den_sub_dvd_lcm
#print axioms diff_preimages_le
#print axioms fourier_mass_upper
#print axioms farey_mass_lower
#print axioms rec_linear
#print axioms rec_quadratic
#print axioms joint_recurrence
#print axioms diophantine_mean
#print axioms two_factor_mean
#print axioms free_factor
#print axioms two_long_factors
#print axioms perron_kernel
#print axioms perron_reduction
#print axioms step2_group
#print axioms fejer_cs
#print axioms tau6_mean
#print axioms gcd_harmonic
#print axioms step4_square
#print axioms typeII_proved
#print axioms landau_dyadic
#print axioms selberg_ap
#print axioms large_sieve
#print axioms w_als
#print axioms muLambda_of_pieces
#print axioms pieceR
#print axioms pieceA1
#print axioms pieceA2
#print axioms pieceA3
#print axioms muLambdaHalf_proved
#print axioms quarter_d3
#print axioms divisor_coeff_bound
#print axioms pair_mass_bound
#print axioms squared_mass
#print axioms fibre_q5
#print axioms selected_second_moment
#print axioms linear_form_fibre
#print axioms divisor_fourier
#print axioms interval_fourier
#print axioms free_factor_B
#print axioms two_long_factors_B
#print axioms lower_block
#print axioms square_discard
#print axioms log_free_factor
#print axioms prime_transfer
#print axioms msum_trivial
#print axioms period_count
#print axioms typeII_closed
#print axioms muLambdaHalf_closed

#print axioms q2_small_den
#print axioms q2_small_den_scaled
#print axioms mFreq_norm_le
#print axioms pairMass_bounds
#print axioms q2_diagonal
#print axioms q2_diagonal_scaled
#print axioms cutoff_sum_bound
#print axioms q2_cutoff
#print axioms RedM.modeSum_mean_square
#print axioms RedM.mean_square_partial
#print axioms RedM.incomplete_kloosterman
#print axioms RedM.crt_rep
#print axioms RedM.four_lift_phase
#print axioms RedM.small_conductor_hits
#print axioms RedM.b4_nonzero
#print axioms TypeI.lem_mass
#print axioms TypeI.Ep_dist_le
#print axioms TypeI.lem_restriction
#print axioms TypeI.lem_walsh
#print axioms TypeI.lem_walsh_exists
#print axioms pCoeff_decay
#print axioms q2_poisson
#print axioms pCoeff_expansion
#print axioms pCoeff_s_deriv_bound
#print axioms q2_offdiag_count
#print axioms q2_offdiag_scaled
#print axioms mem_fourSet_of_dnint
#print axioms RedM.pair_gcd_sum
#print axioms RedM.sqBad_discard
#print axioms RedM.perron_sep
#print axioms RedM.cauchy_y
#print axioms RedM.cutoff_prod_decay
#print axioms RedM.cauchyG_large_gcd
#print axioms RedM.zero_lift_mean_square
#print axioms TypeI.lem_EC

#print axioms Spec.typeI
#print axioms Spec.typeII
#print axioms Spec.muLambdaHalf
#print axioms Spec.ternary
#print axioms Spec.reductionM

end DigitSums.H1
