import ArithmeticJets

-- Section 1: Abstract Arithmetic Jets, Product Laws, and Three-Site Interpolation
#print axioms ArithmeticJets.IsJet.dvd_apply
#print axioms ArithmeticJets.wronskian_dvd_branches
#print axioms ArithmeticJets.wronskian_dvd_of_isJet
#print axioms ArithmeticJets.wronskian_dvd_of_isCoprime
#print axioms ArithmeticJets.poly_wronskian_dvd
#print axioms ArithmeticJets.defect_iff
#print axioms ArithmeticJets.interpolate_iff
#print axioms ArithmeticJets.three_site_poly_interp_iff

-- Section 2: Machine-Verified Depth-1 Counterexample (`ℚ[X^2, X^3]`)
#print axioms ArithmeticJets.CuspRing.natDegree_ne_one
#print axioms ArithmeticJets.CuspRing.isUnit_of_natDegree_eq_zero
#print axioms ArithmeticJets.cusp_pairwise_isRelPrime
#print axioms ArithmeticJets.cusp_relPrime_not_mul_dvd
#print axioms ArithmeticJets.cusp_compatible_not_interpolable

-- Section 3: Buium `p`-Derivations and Sharp Three-Site Bézout–Minimax Attainment on `ℤ`
#print axioms ArithmeticJets.prime_dvd_sub_pow
#print axioms ArithmeticJets.mul_buiumDeriv
#print axioms ArithmeticJets.buiumDeriv_jet_ne
#print axioms ArithmeticJets.pow_succ_dvd_pow_sub_pow
#print axioms ArithmeticJets.buiumDeriv_jet_self
#print axioms ArithmeticJets.buiumDeriv_isJet
#print axioms ArithmeticJets.integer_wronskian
#print axioms ArithmeticJets.exists_optimal_jet_on_triple
#print axioms ArithmeticJets.integer_triple_attainment
#print axioms ArithmeticJets.affine_minimax
#print axioms ArithmeticJets.de_weger_jet_cert

-- Section 4: Function-Field Instantiation — Mason–Stothers `abc` and Polynomial FLT
#print axioms ArithmeticJets.derivative_isJet
#print axioms ArithmeticJets.mason_stothers
#print axioms ArithmeticJets.polynomial_flt

-- Section 5: Non-Collapsing Mixed-Characteristic Flow Legs, Free Quotient, & Intersections
#print axioms ArithmeticJets.frobenius_surjective_mod_p
#print axioms ArithmeticJets.frobenius_bijective_mod_p
#print axioms ArithmeticJets.natCast_floorNNRat_le
#print axioms ArithmeticJets.floorNNRat_add_fracNNRat
#print axioms ArithmeticJets.floorNNRat_add_one
#print axioms ArithmeticJets.fracNNRat_add_one
#print axioms ArithmeticJets.coeffAddHom_apply
#print axioms ArithmeticJets.modLeg_single
#print axioms ArithmeticJets.modLeg_legElem_mul
#print axioms ArithmeticJets.single_add_nat_sub_pow_mem_legIdeal
#print axioms ArithmeticJets.sub_liftModLeg_mem_legIdeal
#print axioms ArithmeticJets.mem_legIdeal_iff_modLeg_eq_zero
#print axioms ArithmeticJets.legIdeal_quotient_torsionFree
#print axioms ArithmeticJets.legElem_ne_zero
#print axioms ArithmeticJets.legElem_pow_mul_mem_pow_succ_iff
#print axioms ArithmeticJets.legIdeal_pow_ne_succ
#print axioms ArithmeticJets.legIdeal_ne_sq
#print axioms ArithmeticJets.polyLegIdeal_isPrime
#print axioms ArithmeticJets.pow_eq_and_pow_eq_imp_mul_pow_sub_one_eq_zero
#print axioms ArithmeticJets.dvd_coeff_zero_mul_legElemAt
#print axioms ArithmeticJets.two_leg_scalar_intersection_iff

-- Section 6: Global All-`ℤ` Localized de Weger Certificates and Exact Optimality
#print axioms ArithmeticJets.deWegerRes_bounds
#print axioms ArithmeticJets.twentyThree_dvd_deWegerNum
#print axioms ArithmeticJets.mul_deWegerLocJet
#print axioms ArithmeticJets.deWegerLocJet_zero
#print axioms ArithmeticJets.deWegerLocJet_jet_three
#print axioms ArithmeticJets.deWegerLocJet_jet_twentyThree
#print axioms ArithmeticJets.deWegerLocJet_wronskian
#print axioms ArithmeticJets.deWegerLocJet_affine_error
#print axioms ArithmeticJets.slope_forces_period
#print axioms ArithmeticJets.exists_small_circle_multiple
#print axioms ArithmeticJets.deWeger_cap10_5_minimax_lower
#print axioms ArithmeticJets.deWegerRho_bounds
#print axioms ArithmeticJets.deWegerSigma_bounds
#print axioms ArithmeticJets.three_dvd_deWegerFirst
#print axioms ArithmeticJets.twentyThree_dvd_deWegerSecond
#print axioms ArithmeticJets.deWegerTwoPrimeJet_zero
#print axioms ArithmeticJets.deWegerTwoPrimeJet_wronskian
#print axioms ArithmeticJets.deWegerTwoPrimeJet_jet_three
#print axioms ArithmeticJets.deWegerTwoPrimeJet_jet_twentyThree
#print axioms ArithmeticJets.deWegerTwoPrimeJet_affine_error
#print axioms ArithmeticJets.deWeger_two_prime_chord_lower

-- Section 7: Characteristic-`p` Spectral Recurrence Collapse (Hankel Rank Kernel)
#print axioms ArithmeticJets.X_pow_char_pow_sub_one
#print axioms ArithmeticJets.isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero
#print axioms ArithmeticJets.isUnit_of_dvd_X_pow_char_pow_sub_one
#print axioms ArithmeticJets.dvd_X_sub_one_pow_of_dvd_mul_and_period
#print axioms ArithmeticJets.int_poly_natDegree_eq_zero_of_mod_p_period

-- Section 8: Flag-Truncated Cartan–Wronskian Supermodular Rearrangement Inequality
#print axioms ArithmeticJets.min_supermodular
#print axioms ArithmeticJets.flag_truncated_rearrangement_le
#print axioms ArithmeticJets.flag_truncated_le_cartan_untruncated

-- Section 9: Dedekind/Chebyshev LCM Identities and Three-Sample Divided-Slope Decoder
#print axioms ArithmeticJets.power_weighted_sum
#print axioms ArithmeticJets.square_weighted_sum
#print axioms ArithmeticJets.weighted_log_lcm
#print axioms ArithmeticJets.half_lt_log_two
#print axioms ArithmeticJets.lcm_rh_base_cases
#print axioms ArithmeticJets.weighted_log_lcm_seven
#print axioms ArithmeticJets.squareJump_eq
#print axioms ArithmeticJets.squareSlope_ramp
#print axioms ArithmeticJets.squareJump_ramp
#print axioms ArithmeticJets.squareJump_affine
#print axioms ArithmeticJets.squareJump_l1_norm
#print axioms ArithmeticJets.threeRadius_eq
#print axioms ArithmeticJets.three_error
#print axioms ArithmeticJets.recover_integer
#print axioms ArithmeticJets.squareJump_normLayer
#print axioms ArithmeticJets.three_layer_stable_recovery
