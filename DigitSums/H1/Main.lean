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

#print axioms Spec.typeI
#print axioms Spec.typeII
#print axioms Spec.muLambdaHalf
#print axioms Spec.ternary
#print axioms Spec.reductionM

end DigitSums.H1
