import ArithmeticJets
import Achievements

-- ============================================================================
-- Part I: Core Algebraic Formalization (`ArithmeticJets.lean`, 93 propositions)
-- ============================================================================

-- Kummer ramification and reduction to a single counting estimate
#print axioms ClassGroupsAndFields.CountingFields.reducedRows_injective_of_not_dvd_discr
#print axioms ClassGroupsAndFields.CountingFields.embeddings_eq_of_not_dvd_discr
#print axioms ArithmeticJets.Kummer.eq_of_pow_eq_of_sub_mem
#print axioms ArithmeticJets.Kummer.map_eq_span_of_radical
#print axioms ArithmeticJets.Kummer.exists_local_generator
#print axioms ArithmeticJets.Kummer.radical_eq_of_congr
#print axioms ArithmeticJets.Kummer.prime_dvd_discr_radical
#print axioms ArithmeticJets.Kummer.exists_integral_realizing_extension
#print axioms ArithmeticJets.Kummer.tower_strictMono
#print axioms ArithmeticJets.Kummer.five_mono
#print axioms ArithmeticJets.Kummer.five_kummer_slack
#print axioms ClassGroupsAndFields.CountingFields.exists_field_cover
#print axioms ClassGroupsAndFields.kummer_count_bound
#print axioms ClassGroupsAndFields.torsion_of_unramified
#print axioms ClassGroupsAndFields.statement_iff_unramified

-- Effective Mordell, Uniform Mordell Count, and Uniform Bombieri-Lang Deductions
#print axioms EffectiveMordell.statement_imp_jointStatement
#print axioms EffectiveMordell.plane_imp_mordellPlaneCurves
#print axioms EffectiveMordell.effectiveMordell_imp_joint_and_planeCurves
#print axioms UniformMordellCountSharp.self_le_iterate_of_self_le
#print axioms UniformMordellCountSharp.apply_le_iterate_of_pos
#print axioms UniformMordellCountSharp.le_jump_and_invariant
#print axioms UniformMordellCountSharp.le_iterate_jump
#print axioms UniformMordellCountSharp.ack_eleven_le_degreeBound
#print axioms UniformMordellCountSharp.uniformMordellCountSharp_count_imp_uniformMordellCount
#print axioms UniformMordellCountSharp.statement_imp_uniformMordellCount
#print axioms UniformBombieriLang.closed_subset
#print axioms UniformBombieriLang.vanishingIdeal_isPrime
#print axioms UniformBombieriLang.subsingleton_of_irred_not_dominates
#print axioms UniformBombieriLang.lang_imp_count
#print axioms UniformBombieriLang.uniformBombieriLang_statement_iff

-- Ideal cubes with prescribed exceptional primes
#print axioms ClassGroupsAndFields.CubicKummer.ideal_cube_remainder
#print axioms ClassGroupsAndFields.CubicKummer.card_primesOver_three_le
#print axioms ClassGroupsAndFields.CubicKummer.liesOver_three_of_mem
#print axioms ClassGroupsAndFields.CubicKummer.ideal_cube_cover

-- Generation by finite-prime inertia
#print axioms ClassGroupsAndFields.CountingFields.ramificationIdx_eq_one_of_inertia_le
#print axioms ClassGroupsAndFields.CountingFields.inertia_le_of_liesOver
#print axioms ClassGroupsAndFields.CountingFields.eq_top_of_normal_overgroups
#print axioms ClassGroupsAndFields.CountingFields.eq_top_of_inertia_le
#print axioms ClassGroupsAndFields.CountingFields.eq_top_of_normal_of_inertia
#print axioms ClassGroupsAndFields.CountingFields.eq_top_of_nilpotent_of_inertia
#print axioms ClassGroupsAndFields.CountingFields.exists_generators_of_cyclic_inertia

-- Exact field-counting reductions
#print axioms ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.multiplicity_of_unramified
#print axioms ClassGroupsAndFields.AbcStatement.tower_mono
#print axioms ClassGroupsAndFields.AbcStatement.tower_succ_input
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.five_le_six
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.transfer_count
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.six_of_five
#print axioms ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.count_cover
#print axioms ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.nearlyLinear_of_discriminantMultiplicity
#print axioms ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.support_pow_le
#print axioms ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.malle_of_local_index
#print axioms ClassGroupsAndFields.statement_iff
#print axioms ClassGroupsAndFields.statement_iff_of_local_index

-- Prescribed ramification through a fourfold tower
#print axioms ClassGroupsAndFields.unramified_below_tower
#print axioms ClassGroupsAndFields.statement_iff_above_tower

-- Cube classes over one ideal remainder
#print axioms ClassGroupsAndFields.CubicKummer.card_le_cube_fibers
#print axioms ClassGroupsAndFields.CubicKummer.cube_factor_class
#print axioms ClassGroupsAndFields.CubicKummer.unitCubeMap_mk
#print axioms ClassGroupsAndFields.CubicKummer.cube_classes_eq_up_to_unit
#print axioms ClassGroupsAndFields.CubicKummer.unit_cube_card
#print axioms ClassGroupsAndFields.CubicKummer.card_fixed_remainder

-- Quadratic fields with prescribed ramification
#print axioms ClassGroupsAndFields.CountingFields.exists_quadratic_generator
#print axioms ClassGroupsAndFields.CountingFields.exists_signed_squarefree
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.one_le_five
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.small_support_le_five
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.quadratic_support_bound
#print axioms ClassGroupsAndFields.CountingFields.adjoin_eq_of_square_factor
#print axioms ClassGroupsAndFields.CountingFields.quadratic_count
#print axioms ClassGroupsAndFields.CountingFields.low_degree_count
#print axioms ClassGroupsAndFields.CountingFields.unramified_of_degree_le_two
#print axioms ClassGroupsAndFields.unramified_iff_degree_ge_three

-- Section 1: Abstract Arithmetic Jets, Product Laws, and Three-Site Interpolation
#print axioms ArithmeticJets.IsJet.dvd_apply
#print axioms ArithmeticJets.wronskian_dvd_branches
#print axioms ArithmeticJets.wronskian_dvd_of_isJet
#print axioms ArithmeticJets.wronskian_dvd_of_isCoprime
#print axioms ArithmeticJets.poly_wronskian_dvd
#print axioms ArithmeticJets.defect_iff
#print axioms ArithmeticJets.interpolate_iff
#print axioms ArithmeticJets.three_site_poly_interp_iff

-- Uniform cost of ramification at small primes
#print axioms ClassGroupsAndFields.CountingFields.wild_cost_le
#print axioms ClassGroupsAndFields.CountingFields.small_support_count
#print axioms ClassGroupsAndFields.CountingFields.wild_factorial_cost
#print axioms ClassGroupsAndFields.CountingFields.wild_factorial_pow_le_five

-- Common Galois overfields and ramification
#print axioms ClassGroupsAndFields.CountingFields.prime_dvd_discr_normalClosure
#print axioms ClassGroupsAndFields.CountingFields.prime_dvd_discr_sup
#print axioms ClassGroupsAndFields.CountingFields.isPGroup_sup
#print axioms ClassGroupsAndFields.CountingFields.exists_common_normal_closure

-- An explicit Hermite count in each degree
#print axioms ClassGroupsAndFields.CountingFields.minkowski_le_degree_bound
#print axioms ClassGroupsAndFields.CountingFields.exists_small_primitive
#print axioms ClassGroupsAndFields.CountingFields.ncard_of_bounded_generators
#print axioms ClassGroupsAndFields.CountingFields.bounded_generator_of_primitive
#print axioms ClassGroupsAndFields.CountingFields.ncard_discr_le
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.hermite_cost
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.ncard_discr_le_tower

-- Field counts for 2-power normal closures
#print axioms ClassGroupsAndFields.CountingFields.finite_subfields_le
#print axioms ClassGroupsAndFields.CountingFields.ncard_subfields_eq_index
#print axioms ClassGroupsAndFields.CountingFields.ncard_quadratic_le_of_support
#print axioms ClassGroupsAndFields.CountingFields.two_group_field_count
#print axioms ClassGroupsAndFields.CountingFields.factorial_small_prime_cost
#print axioms ClassGroupsAndFields.CountingFields.factorial_pow_le_five
#print axioms ClassGroupsAndFields.CountingFields.unramified_two_group

-- Kummer radicals and class group fibers
#print axioms ArithmeticJets.Kummer.descend_of_embeddings
#print axioms ArithmeticJets.Kummer.card_le_of_radicals
#print axioms ArithmeticJets.Kummer.mk0_eq_of_kummer
#print axioms ArithmeticJets.Kummer.exists_adjoin_radical
#print axioms ArithmeticJets.Kummer.pow_eq_one_of_realized
#print axioms ArithmeticJets.Kummer.card_realizedClasses_le
#print axioms ArithmeticJets.Kummer.exists_realizing_extension
#print axioms ArithmeticJets.Kummer.torsion_le_of_cover

-- Subgroup growth in finite 2-groups
#print axioms ArithmeticJets.TwoGroup.exists_separating_generators
#print axioms ArithmeticJets.TwoGroup.pow_card_le_characters
#print axioms ArithmeticJets.TwoGroup.card_characters_le
#print axioms ArithmeticJets.TwoGroup.index_count_of_generators
#print axioms ArithmeticJets.TwoGroup.exists_generators_card_le
#print axioms ArithmeticJets.TwoGroup.index_count_le

-- Zero-Loss SzpiroConjectureSharp.OverField and SerreUniformityQuestion Reductions
#print axioms SzpiroConjectureSharp.Corollaries.logMinDisc_le_naiveCurveHeight
#print axioms SzpiroConjectureSharp.Corollaries.jInv_variableChange
#print axioms SzpiroConjectureSharp.Corollaries.posLog_eq_log_max_one
#print axioms SzpiroConjectureSharp.Corollaries.arch_sum_log_max_eq_sum_infinitePlace
#print axioms SzpiroConjectureSharp.Corollaries.integralAt_c₄_and_Δ
#print axioms SzpiroConjectureSharp.Corollaries.exists_model_not_divAt
#print axioms SzpiroConjectureSharp.Corollaries.posLog_adicAbv_jInv_le_minDiscOrd
#print axioms SzpiroConjectureSharp.Corollaries.finite_gt_one_places
#print axioms SzpiroConjectureSharp.Corollaries.finite_support_minDiscOrd
#print axioms SzpiroConjectureSharp.Corollaries.absoluteLogHeight_jInv_le_naiveCurveHeight
#print axioms SzpiroConjectureSharp.Corollaries.generalisedSzpiro_imp_szpiro
#print axioms SzpiroConjectureSharp.Corollaries.generalisedSzpiro_imp_jInvariantHeight
#print axioms SzpiroConjectureSharp.Corollaries.szpiro_three_iff_generalised
#print axioms SzpiroConjectureSharp.overField_iff_generalised
#print axioms SerreUniformityQuestion.full_imp_containsSpecialLinear
#print axioms SerreUniformityQuestion.pow2_lt_pow2
#print axioms SerreUniformityQuestion.pow2_le_pow2
#print axioms SerreUniformityQuestion.tower_mul_self_lt_next
#print axioms SerreUniformityQuestion.serre_threshold_lt_strong_threshold
#print axioms SerreUniformityQuestion.largeImageAbove_imp_strongUniformity
#print axioms SerreUniformityQuestion.serre_statement_iff
#print axioms SerreUniformityQuestion.prime_not_dvd_discr_rat
#print axioms SerreUniformityQuestion.largeImageAbove_imp_serreUniformityRatAbove
#print axioms SerreUniformityQuestion.strongUniformity_imp_serreUniformityRatAbove
#print axioms SerreUniformityQuestion.serreUniformity_imp_serreUniformityRatAbove
#print axioms SerreUniformityQuestion.two_pow_two_pow_lt_mul
#print axioms SerreUniformityQuestion.two_pow_two_pow_mul_lt
#print axioms SerreUniformityQuestion.tower3_lt_tower3
#print axioms SerreUniformityQuestion.serre_rat_threshold_hierarchy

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

-- Relative `abc` All-Degrees Diagonal Deductions & Effective Subspace-to-Roth Bridges
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.log_natCast_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.logarithmicRadical_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.discrLogRatio_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.one_le_one_add_log_finrank
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeAt_one_imp_allFieldsAt_tight
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeAt_one_imp_allFieldsAt
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.abcRelativeFixedDegree_imp_slopeOneWith
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.allFieldsAt_mono
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.slopeOneWith_mono
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.slopeTwoWith_mono
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_relFixedConstE
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_relFixedConstC
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_slopeTwoExplicitC
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_slopeOneExplicitB
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_slopeOneExplicitC
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.computable_abcRelative_towers
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.allFieldsAt_imp_naturalInequalityAt
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeAt_one_imp_naturalInequalityAt
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.log2Rec_eq_nat_log2
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_nat_log2
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec_singleBound_uncurried
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.computable_singleBound_uncurried
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.primrec₂_singleBound
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.computable₂_singleBound
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.infiniteNorm_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.infiniteNorm_pos_of_ne_zero
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.finiteNorm_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.finiteNorm_pos_of_ne_zero
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeLogHeight_eq_mulHeight
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.one_le_relativeLogHeight_of_ne_zero
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeLogHeight_pos_of_ne_zero
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeLogHeight_zero
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.relativeLogHeight_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.affineHeight_eq_logHeight_div
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.affineHeight_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.formHeight_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.listHeight_nonneg
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.logHeight₁_ratio_eq_finrank_mul_affineHeight
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.hyperplane_orth_ratio_logHeight₁_eq
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.hyperplane_orth_ratio_logHeight₁_le
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.finite_ratios_of_hyperplane_bound
#print axioms ArithmeticJets.RelativeAbcAndSubspaceBridges.effectiveSubspace_r2_imp_finite_approx_ratios

-- Dedekind quotient reduction to maximal embedded subfields
#print axioms ArithmeticJets.DedekindMaximal.ideal_count_eq
#print axioms ArithmeticJets.DedekindMaximal.zeta_eq
#print axioms ArithmeticJets.DedekindMaximal.degree_lt
#print axioms ArithmeticJets.DedekindMaximal.factor_of_le
#print axioms ArithmeticJets.DedekindMaximal.quotient_iff_maximal

-- Dedekind Euler products, quotient equations and regularized zeros
#print axioms ArithmeticJets.DedekindEuler.summable_ideal_cpow
#print axioms ArithmeticJets.DedekindEuler.dedekind_eq_ideal_tsum
#print axioms ArithmeticJets.DedekindEuler.ideal_sieve
#print axioms ArithmeticJets.DedekindEuler.dedekind_ne_zero
#print axioms ArithmeticJets.DedekindEuler.dedekind_hasProd
#print axioms ArithmeticJets.DedekindEuler.dedekind_differentiableOn
#print axioms ArithmeticJets.DedekindEuler.extension_iff
#print axioms ArithmeticJets.DedekindEuler.quotient_differentiableOn
#print axioms ArithmeticJets.DedekindEuler.compositum_differentiableOn
#print axioms ArithmeticJets.DedekindEuler.quotient_iff
#print axioms ArithmeticJets.DedekindEuler.compositum_iff
#print axioms ArithmeticJets.DedekindEuler.regularized_at_one
#print axioms ArithmeticJets.DedekindEuler.regularized_zero
#print axioms ArithmeticJets.DedekindEuler.erh_zeros_iff

-- Dedekind compositum quotients over intermediate fields
#print axioms ArithmeticJets.DedekindCompositum.zeta_eq
#print axioms ArithmeticJets.DedekindCompositum.ratio_comm
#print axioms ArithmeticJets.DedekindCompositum.ratio_of_le
#print axioms ArithmeticJets.DedekindCompositum.finite_below
#print axioms ArithmeticJets.DedekindCompositum.strict_degree
#print axioms ArithmeticJets.DedekindCompositum.combine
#print axioms ArithmeticJets.DedekindCompositum.ratio_of_test
#print axioms ArithmeticJets.DedekindCompositum.compositum_iff_test

-- Nonvanishing of the regularization on the boundary
#print axioms ArithmeticJets.DedekindEuler.phase_log_nonneg
#print axioms ArithmeticJets.DedekindEuler.phase_product_bound
#print axioms ArithmeticJets.DedekindEuler.norm_factor_bound
#print axioms ArithmeticJets.DedekindEuler.three_point_bound
#print axioms ArithmeticJets.DedekindEuler.shifted_bound
#print axioms ArithmeticJets.DedekindEuler.boundary_ne_zero
#print axioms ArithmeticJets.DedekindEuler.erh_open_strip_iff
#print axioms ArithmeticJets.DedekindEuler.erh_statement_iff

-- Sampled arithmetic jet growth, zero-prefix binomial minima, and sparse Mahler series
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_apply
#print axioms ArithmeticJets.SampledGrowth.firstCongModulus_pos
#print axioms ArithmeticJets.SampledGrowth.mahlerMod1_pos
#print axioms ArithmeticJets.SampledGrowth.evenJetModulus_pos
#print axioms ArithmeticJets.SampledGrowth.firstCongModulus_dvd_mahlerMod1
#print axioms ArithmeticJets.SampledGrowth.prime_dvd_choose_add_prime_pow_sub
#print axioms ArithmeticJets.SampledGrowth.prime_dvd_firstCongModulus_mul_choose_sub
#print axioms ArithmeticJets.SampledGrowth.prod_primes_dvd_of_forall
#print axioms ArithmeticJets.SampledGrowth.firstCongModulus_dvd_iff
#print axioms ArithmeticJets.SampledGrowth.prime_dvd_mahlerMod1_mul_choose_sub
#print axioms ArithmeticJets.SampledGrowth.mahlerMod1_one_eq_lcmUpTo
#print axioms ArithmeticJets.SampledGrowth.nat_log_div_two_eq_log_sqrt
#print axioms ArithmeticJets.SampledGrowth.evenJetModulus_eq_lcmUpTo_sqrt
#print axioms ArithmeticJets.SampledGrowth.evenJetModulus_sq_eq_lcmUpTo
#print axioms ArithmeticJets.SampledGrowth.prime_dvd_evenJetModulus_mul_choose_sub
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_congr
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_zero
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_add
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_const_mul
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_sum
#print axioms ArithmeticJets.SampledGrowth.newton_forward_expansion
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_zero_on_grid_of_succ
#print axioms ArithmeticJets.SampledGrowth.natAbs_le_gridSupNorm
#print axioms ArithmeticJets.SampledGrowth.zero_prefix_newton_multiple
#print axioms ArithmeticJets.SampledGrowth.zero_prefix_min_sup_norm
#print axioms ArithmeticJets.SampledGrowth.zero_prefix_eq_min_iff
#print axioms ArithmeticJets.SampledGrowth.evenSquareMinNorm_attained
#print axioms ArithmeticJets.SampledGrowth.even_square_minima_recover_weighted_lcm
#print axioms ArithmeticJets.SampledGrowth.sparseJet_zero
#print axioms ArithmeticJets.SampledGrowth.sparseJet_eq_sum_range_of_le
#print axioms ArithmeticJets.SampledGrowth.sparseJet_eq_stage_of_le
#print axioms ArithmeticJets.SampledGrowth.sparseJet_sup_norm_le
#print axioms ArithmeticJets.SampledGrowth.sparseJet_mod_prime_period
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_choose_succ
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_choose_zero
#print axioms ArithmeticJets.SampledGrowth.sparseJet_fwdDiff_at_gap
#print axioms ArithmeticJets.SampledGrowth.sparseJet_fwdDiff_ne_zero
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_pow_eq_zero_of_lt
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_poly_eval_eq_zero
#print axioms ArithmeticJets.SampledGrowth.fwdDiff_iterate_intCast_rat
#print axioms ArithmeticJets.SampledGrowth.sparseJet_not_polynomial
#print axioms ArithmeticJets.SampledGrowth.signWeight_ne_zero
#print axioms ArithmeticJets.SampledGrowth.signedSparseJet_injective
#print axioms ArithmeticJets.SampledGrowth.signedSparseJet_family_properties

-- Explicit Erdos-Szemeredi h-fold reduction and Dedekind Grassmann fixed-subspace bounds
#print axioms ErdosSzemeredi.AbcStatement.tower_mono
#print axioms ErdosSzemeredi.AbcStatement.id_le_tower
#print axioms ErdosSzemeredi.AbcStatement.one_le_tower_of_pos
#print axioms ErdosSzemeredi.AbcStatement.two_mul_tower_le_succ
#print axioms ErdosSzemeredi.AbcStatement.tower_eight_sq_le_succ
#print axioms ErdosSzemeredi.AbcStatement.tower_nine_pow_le_succ
#print axioms ErdosSzemeredi.AbcStatement.two_pow_le_tower_nine_succ
#print axioms ErdosSzemeredi.Corollaries.SumProduct.sums_nonempty
#print axioms ErdosSzemeredi.Corollaries.SumProduct.prods_nonempty
#print axioms ErdosSzemeredi.Corollaries.SumProduct.sums_mono
#print axioms ErdosSzemeredi.Corollaries.SumProduct.prods_mono
#print axioms ErdosSzemeredi.Corollaries.SumProduct.card_sums_le_pow
#print axioms ErdosSzemeredi.Corollaries.SumProduct.card_prods_le_pow
#print axioms ErdosSzemeredi.Corollaries.SumProduct.card_le_card_sums_one
#print axioms ErdosSzemeredi.Corollaries.SumProduct.card_le_card_prods_one
#print axioms ErdosSzemeredi.Corollaries.SumProduct.add_sums_subset_sums_succ
#print axioms ErdosSzemeredi.Corollaries.SumProduct.mul_prods_subset_prods_succ
#print axioms ErdosSzemeredi.Corollaries.SumProduct.zero_notMem_prods
#print axioms ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.manyTerms_of_threeSets
#print axioms ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.statement_iff_threeSets
#print axioms DedekindConjecture.entireFactor_refl
#print axioms DedekindConjecture.entireFactor_trans
#print axioms DedekindConjecture.quotient_tower_trans
#print axioms DedekindConjecture.compositum_of_le_left
#print axioms DedekindConjecture.compositum_of_le_right
#print axioms DedekindConjecture.entire_quotient_eval_one
#print axioms DedekindConjecture.mem_fixedSubmodule_iff
#print axioms DedekindConjecture.fixedSubmodule_anti
#print axioms DedekindConjecture.fixedSubmodule_sup_eq_inf
#print axioms DedekindConjecture.sup_fixedSubmodule_le_inf
#print axioms DedekindConjecture.grassmann_fixed_finrank_le
#print axioms DedekindConjecture.grassmann_fixed_finrank_deficit_eq
#print axioms DedekindConjecture.rep_grassmann_fixed_finrank_le

-- Global Wronskian attainment for primitive integer triples
#print axioms ArithmeticJets.wronskian_linear_combination
#print axioms ArithmeticJets.wronskian_reflection
#print axioms ArithmeticJets.integer_wronskian_product
#print axioms ArithmeticJets.integer_wronskian_endpoint
#print axioms ArithmeticJets.integer_wronskian_prime
#print axioms ArithmeticJets.integer_wronskian_subset
#print axioms ArithmeticJets.integer_global_attainment
#print axioms ArithmeticJets.RationalAbc.fits_iff
#print axioms ArithmeticJets.RationalAbc.naturalInequalityAt_iff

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

-- Rational-field ERH and the quotient zero test
#print axioms ArithmeticJets.RationalERH.rational_span_absNorm
#print axioms ArithmeticJets.RationalERH.rational_ideal_count
#print axioms ArithmeticJets.RationalERH.rational_dedekind_eq
#print axioms ArithmeticJets.RationalERH.regularized_one
#print axioms ArithmeticJets.RationalERH.regularized_eq
#print axioms ArithmeticJets.RationalERH.regularized_entire
#print axioms ArithmeticJets.RationalERH.entire_eq
#print axioms ArithmeticJets.RationalERH.regularized_zeros_iff
#print axioms ArithmeticJets.RationalERH.rational_agreement
#print axioms ArithmeticJets.RationalERH.rational_unique
#print axioms ArithmeticJets.RationalERH.rational_erh_iff
#print axioms ArithmeticJets.RationalERH.rh_of_erh
#print axioms ArithmeticJets.RationalERH.quotient_agreement
#print axioms ArithmeticJets.RationalERH.field_erh_iff_of_quotient
#print axioms ArithmeticJets.RationalERH.erh_iff_of_quotients

-- Frobenius cycles on inertia orbits
#print axioms ArithmeticJets.ArtinFactors.det_single
#print axioms ArithmeticJets.ArtinFactors.det_by_orbits
#print axioms ArithmeticJets.ArtinFactors.det_perm_action
#print axioms ArithmeticJets.ArtinFactors.det_cycle_product
#print axioms ArithmeticJets.ArtinFactors.det_orbit_action
#print axioms ArithmeticJets.ArtinFactors.IsEulerFactor.permutation

-- Local Artin factors at finite places
#print axioms ArithmeticJets.ArtinFactors.map_inertiaInvariants
#print axioms ArithmeticJets.ArtinFactors.exists_eulerFactor

-- Prime labels for Frobenius cycles on inertia orbits
#print axioms ArithmeticJets.ArtinFactors.sameCycle_iff_decomposition
#print axioms ArithmeticJets.ArtinFactors.stabilizer_eq_inertia_mul_pow
#print axioms ArithmeticJets.ArtinFactors.IsFrobeniusAt.exists_inertia_mul_pow
#print axioms ArithmeticJets.ArtinFactors.under_inv_smul_eq_iff
#print axioms ArithmeticJets.ArtinFactors.primeOfCoset_mk
#print axioms ArithmeticJets.ArtinFactors.primeOfCoset_surjective
#print axioms ArithmeticJets.ArtinFactors.primeOfCoset_eq_iff
#print axioms ArithmeticJets.ArtinFactors.primeOfInertia_surjective
#print axioms ArithmeticJets.ArtinFactors.IsFrobeniusAt.prime_eq_iff

-- Absolute convergence and nonvanishing of the Artin product
#print axioms ArithmeticJets.ArtinFactors.det_one_sub_smul_eq_prod
#print axioms ArithmeticJets.ArtinFactors.norm_charpoly_root
#print axioms ArithmeticJets.ArtinFactors.norm_prod_sub_one_le
#print axioms ArithmeticJets.ArtinFactors.det_estimate_of_pow_eq_one
#print axioms ArithmeticJets.ArtinFactors.dedekind_summable
#print axioms ArithmeticJets.ArtinFactors.summable_ideal_norm
#print axioms ArithmeticJets.ArtinFactors.summable_prime_norm
#print axioms ArithmeticJets.ArtinFactors.prime_cpow_norm
#print axioms ArithmeticJets.ArtinFactors.prime_cpow_lt_one
#print axioms ArithmeticJets.ArtinFactors.restricted_pow_eq_one
#print axioms ArithmeticJets.ArtinFactors.IsEulerFactor.estimate
#print axioms ArithmeticJets.ArtinFactors.summable_factor_sub_one
#print axioms ArithmeticJets.ArtinFactors.hasProd_artin
#print axioms ArithmeticJets.ArtinFactors.artin_hasProd_iff

-- Artin factors on complementary subrepresentations
#print axioms ArithmeticJets.ArtinFactors.split_eulerFactor
#print axioms ArithmeticJets.ArtinFactors.entireFactors_of_split
#print axioms ArithmeticJets.ArtinFactors.entireFactors_zero
#print axioms ArithmeticJets.ArtinFactors.entireFactors_of_no_fixed
#print axioms ArithmeticJets.ArtinFactors.artin_iff_no_fixed

-- Holomorphy on the half-plane of absolute convergence
#print axioms ArithmeticJets.ArtinFactors.differentiableOn_tprod_of_summable
#print axioms ArithmeticJets.ArtinFactors.IsEulerFactor.differentiable
#print axioms ArithmeticJets.ArtinFactors.IsEulerFactor.differentiable_cpow
#print axioms ArithmeticJets.ArtinFactors.factor_bound_on_halfPlane
#print axioms ArithmeticJets.ArtinFactors.differentiableOn_artinProduct
#print axioms ArithmeticJets.ArtinFactors.artin_condition_iff
#print axioms ArithmeticJets.ArtinFactors.transport_invariants
#print axioms ArithmeticJets.ArtinFactors.IsEulerFactor.unique
#print axioms ArithmeticJets.ArtinFactors.existsUnique_eulerFactor
#print axioms ArithmeticJets.ArtinFactors.artin_condition_iff_one

-- Zilber-Pink Effective-to-Qualitative and Combinatorial Habegger-Pila Reductions
#print axioms ZilberPinkConjecture.PureShimuraBounds.abs_lie_coeff_le_triple_sum
#print axioms ZilberPinkConjecture.PureShimuraBounds.exists_small_and_index
#print axioms ZilberPinkConjecture.PureShimuraBounds.effectiveBound_imp_optFinite
#print axioms ZilberPinkConjecture.MixedShimuraBounds.heightAtMost_of_vecHeight_le
#print axioms ZilberPinkConjecture.MixedShimuraBounds.exists_small_and_index
#print axioms ZilberPinkConjecture.MixedShimuraBounds.effectiveBound_imp_optFinite
#print axioms ZilberPinkConjecture.HabeggerPila.chains_mono
#print axioms ZilberPinkConjecture.HabeggerPila.chains_subset_ambient
#print axioms ZilberPinkConjecture.HabeggerPila.chains_bddAbove
#print axioms ZilberPinkConjecture.HabeggerPila.krullDim_le_top
#print axioms ZilberPinkConjecture.HabeggerPila.zero_mem_chains
#print axioms ZilberPinkConjecture.HabeggerPila.krullDim_mem_chains
#print axioms ZilberPinkConjecture.HabeggerPila.krullDim_mono
#print axioms ZilberPinkConjecture.HabeggerPila.krullDim_strictMono
#print axioms ZilberPinkConjecture.HabeggerPila.defect_eq_of_isLeast
#print axioms ZilberPinkConjecture.HabeggerPila.exists_optimal_superset
#print axioms ZilberPinkConjecture.HabeggerPila.optFinite_imp_atypFinite
#print axioms ZilberPinkConjecture.OptimalSubvarieties.subvariety_subset_ambient
#print axioms ZilberPinkConjecture.OptimalSubvarieties.optFinite_imp_atypFinite
#print axioms ZilberPinkConjecture.OptimalSubvarieties.zilberPinkHolds_iff_optFinite
#print axioms ZilberPinkConjecture.PureShimura.subvariety_subset_hermitianDomain
#print axioms ZilberPinkConjecture.PureShimura.optFinite_imp_atypFinite
#print axioms ZilberPinkConjecture.zilberPink_statement_iff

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

-- Projective heights of pairwise differences
#print axioms ArithmeticJets.DifferenceHeight.affine
#print axioms ArithmeticJets.DifferenceHeight.restrict_le
#print axioms ArithmeticJets.DifferenceHeight.ratio_le
#print axioms ArithmeticJets.DifferenceHeight.signed_le
#print axioms ArithmeticJets.DifferenceHeight.two_values
#print axioms ArithmeticJets.DifferenceHeight.small
#print axioms ArithmeticJets.DifferenceHeight.three
#print axioms ArithmeticJets.DifferenceHeight.three_normalized
#print axioms ArithmeticJets.DifferenceHeight.nonarch_max
#print axioms ArithmeticJets.DifferenceHeight.local_max_le
#print axioms ArithmeticJets.DifferenceHeight.centered_bounds
#print axioms ArithmeticJets.DifferenceHeight.normalized_bounds
#print axioms ArithmeticJets.DifferenceHeight.sharp_example
#print axioms SharpMordellConjecture.line_bound_nonneg
#print axioms SharpMordellConjecture.line_height_small
#print axioms SharpMordellConjecture.cubic_injective
#print axioms SharpMordellConjecture.line_height_three_iff
#print axioms SharpMordellConjecture.line_range_iff
#print axioms SharpMordellConjecture.diagonal_line_iff
#print axioms ArithmeticJets.DifferenceHeight.logHeight_le_sum_logHeight₁
#print axioms ArithmeticJets.DifferenceHeight.anchored_sum
#print axioms ArithmeticJets.DifferenceHeight.anchored_sum_erase
#print axioms ArithmeticJets.DifferenceHeight.quad_height
#print axioms ArithmeticJets.DifferenceHeight.quad_lower
#print axioms ArithmeticJets.DifferenceHeight.integral_triple_le
#print axioms ArithmeticJets.DifferenceHeight.quad_omit_le
#print axioms ArithmeticJets.DifferenceHeight.quad_triple_le
#print axioms ArithmeticJets.DifferenceHeight.unbounded_triple_gap
#print axioms ArithmeticJets.DifferenceHeight.integral_coordinates
#print axioms ArithmeticJets.DifferenceHeight.extend_integral_height
#print axioms ArithmeticJets.DifferenceHeight.infinite_part_eq_prod_embeddings
#print axioms ArithmeticJets.DifferenceHeight.infinite_part_map
#print axioms ArithmeticJets.DifferenceHeight.finite_part_map
#print axioms ArithmeticJets.DifferenceHeight.mulHeight_map
#print axioms ArithmeticJets.DifferenceHeight.logHeight_map
#print axioms ArithmeticJets.DifferenceHeight.normalized_logHeight_map
#print axioms ArithmeticJets.DifferenceHeight.normalized_height_map
#print axioms ArithmeticJets.DifferenceHeight.map_factorization
#print axioms ArithmeticJets.DifferenceHeight.common_number_field
#print axioms ArithmeticJets.DifferenceHeight.height_le_of_range_subset
#print axioms ArithmeticJets.DifferenceHeight.mem_range_iff_eval_prod_eq_zero
#print axioms ArithmeticJets.DifferenceHeight.height_eq_of_prod_eq
#print axioms ArithmeticJets.DifferenceHeight.normalized_height_embedding
#print axioms ArithmeticJets.DifferenceHeight.normalized_height_eq_of_factorizations
#print axioms ArithmeticJets.DifferenceHeight.splitting_degree_dvd_factorial
#print axioms ArithmeticJets.DifferenceHeight.exists_root_list
#print axioms ArithmeticJets.DifferenceHeight.exists_factorization_of_degree_dvd
#print axioms ArithmeticJets.DifferenceHeight.root_height_bound_iff_degree_dvd

-- Proportional small gaps at prime exponents
#print axioms ArithmeticJets.FueterPolya.low_degree_surjective
#print axioms ArithmeticJets.FueterPolya.proper_curve_degree
#print axioms ArithmeticJets.FueterPolya.line_injective_not_surjective
#print axioms ArithmeticJets.FueterPolya.line_eval
#print axioms ArithmeticJets.FueterPolya.line_degree_le
#print axioms ArithmeticJets.FueterPolya.line_degree_ge
#print axioms ArithmeticJets.FueterPolya.pairing_degree_ge
#print axioms ArithmeticJets.FueterPolya.no_pairing_iff_line_test
#print axioms ArithmeticJets.FueterPolya.inverse_class_gap
#print axioms ArithmeticJets.FueterPolya.missing_class_below
#print axioms ArithmeticJets.FueterPolya.padic_sum_lower_bound
#print axioms ArithmeticJets.FueterPolya.eval_padic_lower_bound
#print axioms ArithmeticJets.FueterPolya.diagonal_valuation
#print axioms ArithmeticJets.FueterPolya.diagonal_eq_zero_iff
#print axioms ArithmeticJets.FueterPolya.diagonal_lower
#print axioms ArithmeticJets.FueterPolya.diagonal_upper
#print axioms ArithmeticJets.FueterPolya.leading_valuation_classes
#print axioms ArithmeticJets.FueterPolya.diagonal_not_surjective
#print axioms ArithmeticJets.FueterPolya.diagonal_not_pairing
#print axioms ArithmeticJets.FueterPolya.small_prime_coprime
#print axioms ArithmeticJets.FueterPolya.coprime_prime_gap
#print axioms ArithmeticJets.FueterPolya.coprime_gap_lift
#print axioms ArithmeticJets.FueterPolya.prime_exp_gap_emultiplicity
#print axioms ArithmeticJets.FueterPolya.prime_exp_gap_lift
#print axioms ArithmeticJets.FueterPolya.exponential_gap_unit
#print axioms ArithmeticJets.FueterPolya.exponential_gap_valuation
#print axioms ArithmeticJets.FueterPolya.modEq_one_of_prime_factors
#print axioms ArithmeticJets.FueterPolya.reduced_gap_prime
#print axioms ArithmeticJets.FueterPolya.reduced_collision_gaps
#print axioms ArithmeticJets.FueterPolya.small_prime_gap
#print axioms ArithmeticJets.FueterPolya.gap_eq_of_small_factors
#print axioms ArithmeticJets.FueterPolya.small_power_bound
#print axioms ArithmeticJets.FueterPolya.small_gap_lift
#print axioms ArithmeticJets.FueterPolya.small_gap_unit
#print axioms ArithmeticJets.FueterPolya.gap_at_exponent
#print axioms ArithmeticJets.FueterPolya.normalized_gap_valuation
#print axioms ArithmeticJets.FueterPolya.primitive_small_gaps
#print axioms ArithmeticJets.FueterPolya.proportional_small_gaps
#print axioms ArithmeticJets.FueterPolya.nonproportional_size

-- Fermat and Mersenne prime boxes
#print axioms ArithmeticJets.FueterPolya.inverse_endpoint_mod
#print axioms ArithmeticJets.FueterPolya.direct_endpoint_mod
#print axioms ArithmeticJets.FueterPolya.period_modulus
#print axioms ArithmeticJets.FueterPolya.odd_two_power_mod
#print axioms ArithmeticJets.FueterPolya.odd_two_power_cancel
#print axioms ArithmeticJets.FueterPolya.three_pow_two_exact
#print axioms ArithmeticJets.FueterPolya.mersenne_power_small
#print axioms ArithmeticJets.FueterPolya.fermat_ratio_impossible
#print axioms ArithmeticJets.FueterPolya.mersenne_ratio_eq
#print axioms ArithmeticJets.FueterPolya.inverse_ratio_no_lift
#print axioms ArithmeticJets.FueterPolya.separates_box_dyadic_primes
#print axioms ArithmeticJets.FueterPolya.dyadic_prime_height

-- Odd endpoint ratios modulo powers of two
#print axioms ArithmeticJets.FueterPolya.odd_gap_endpoint
#print axioms ArithmeticJets.FueterPolya.odd_collision_residue
#print axioms ArithmeticJets.FueterPolya.odd_ratio_dvd
#print axioms ArithmeticJets.FueterPolya.odd_ratio_eq
#print axioms ArithmeticJets.FueterPolya.odd_small_gap
#print axioms ArithmeticJets.FueterPolya.signed_endpoint_order
#print axioms ArithmeticJets.FueterPolya.small_height_dyadic
#print axioms ArithmeticJets.FueterPolya.eleven_endpoint_exclusion
#print axioms ArithmeticJets.FueterPolya.separates_box_five
#print axioms ArithmeticJets.FueterPolya.separates_box_eleven

-- Zero fiber at the exponent prime
#print axioms ArithmeticJets.FueterPolya.pow_shift_sq
#print axioms ArithmeticJets.FueterPolya.prime_pow_reduction
#print axioms ArithmeticJets.FueterPolya.wieferich_cancel
#print axioms ArithmeticJets.FueterPolya.value_dvd_iff_line
#print axioms ArithmeticJets.FueterPolya.value_next_digit
#print axioms ArithmeticJets.FueterPolya.value_square_iff
#print axioms ArithmeticJets.FueterPolya.value_residues_iff
#print axioms ArithmeticJets.FueterPolya.value_power_descent
#print axioms ArithmeticJets.FueterPolya.value_power_iff
#print axioms ArithmeticJets.FueterPolya.collision_common_powers
#print axioms ArithmeticJets.FueterPolya.value_power_jump
#print axioms ArithmeticJets.FueterPolya.eleven_zero_lift

-- Odd exponents minimal for divisibility
#print axioms ArithmeticJets.FueterPolya.separates_of_dvd
#print axioms ArithmeticJets.FueterPolya.minimal_exponents
#print axioms ArithmeticJets.FueterPolya.strict_threshold
#print axioms ArithmeticJets.FueterPolya.tower_threshold

-- Real directions at infinity for polynomials covering all natural numbers
#print axioms ArithmeticJets.FueterPolya.outside_lattice_box
#print axioms ArithmeticJets.FueterPolya.compact_boundary_zero
#print axioms ArithmeticJets.FueterPolya.scaledForm_eval
#print axioms ArithmeticJets.FueterPolya.scaledForm_continuous
#print axioms ArithmeticJets.FueterPolya.scaledForm_zero
#print axioms ArithmeticJets.FueterPolya.scaled_small
#print axioms ArithmeticJets.FueterPolya.leading_zero_of_covers_nat
#print axioms ArithmeticJets.FueterPolya.leading_nonzero_excludes_ranges

-- Section 7: Characteristic-`p` Spectral Recurrence Collapse (Hankel Rank Kernel)
#print axioms ArithmeticJets.X_pow_char_pow_sub_one
#print axioms ArithmeticJets.isCoprime_X_pow_char_pow_sub_one_of_eval_one_ne_zero
#print axioms ArithmeticJets.isUnit_of_dvd_X_pow_char_pow_sub_one
#print axioms ArithmeticJets.dvd_X_sub_one_pow_of_dvd_mul_and_period
#print axioms ArithmeticJets.int_poly_natDegree_eq_zero_of_mod_p_period

-- Bogomolov-Miyaoka-Yau Section/Parshin-Zhang, Lang-Silverman OverGround, & EffectiveMordellSharp
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.restrict_pullbackSection
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.ringOfIntegers_smul_field_smul
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.span_range_restrict_smul_power_eq
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.globalSections_mem_iff_forall_generator
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.exists_local_generator_of_mem_globalSections
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.sectionIdentities_iff_four
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.sectionIdentities_iff_gluing
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.rho_nonneg_of_nonneg
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.rho_le_min
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.one_div_natCast_le_one
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.log_natCast_nonneg
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.tau_nonneg
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.tau_le_two_mul_genus_sub_two
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.exists_model_card_node_le_nu_toNat
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.tau_le_min_toNat
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.finsum_cond_nu_ne_zero_eq_sum
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.finsum_tau_add_eps_le_one_add_eps_mul
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.finsum_scaled_tau_le_four_mul_genus_add_two
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.boundsWith_iff_three
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.computableBounds_iff_three
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.module_mono
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.generates_mono
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.over_of_sublevel_generates
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.overGround_iff_two
#print axioms ArithmeticJets.BogomolovMiyaokaYauAndLangSilverman.langSilvermanConjecture_statement_iff
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_of_absoluteLogHeight_le
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.exists_uniform_coeff_height_bound
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_plane_points_of_allDegrees_mordell
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_siegel_integral_points_of_allDegrees_siegel
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_nth_roots_fiber
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_superelliptic_points_of_superelliptic
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.isNormalizedProjRep_ne_zero
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.existsUnique_smul_normalizedProjRep
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.finite_smoothPlane_proj_points_of_smoothPlane
#print axioms ArithmeticJets.EffectiveMordellSharpDeductions.effectiveMordellSharp_imp_qualitative_finiteness

-- Weighted degrees on the integer lattice
#print axioms ArithmeticJets.FueterPolya.leading_sum_nonneg
#print axioms ArithmeticJets.FueterPolya.weighted_ray_eval
#print axioms ArithmeticJets.FueterPolya.weighted_part_eval
#print axioms ArithmeticJets.FueterPolya.weighted_top_nonzero
#print axioms ArithmeticJets.FueterPolya.weighted_top_nonneg
#print axioms ArithmeticJets.FueterPolya.lattice_weighted_even
#print axioms ArithmeticJets.FueterPolya.weighted_degree_of_support
#print axioms ArithmeticJets.FueterPolya.odd_weighted_unbounded
#print axioms ArithmeticJets.FueterPolya.natural_range_degrees
#print axioms ArithmeticJets.FueterPolya.exposed_coeff_even

-- Rational binary cubic obstruction
#print axioms ArithmeticJets.FueterPolya.cubic_expansion
#print axioms ArithmeticJets.FueterPolya.cubic_top_ne
#print axioms ArithmeticJets.FueterPolya.cubic_det_direction
#print axioms ArithmeticJets.FueterPolya.ray_coeff_dichotomy
#print axioms ArithmeticJets.FueterPolya.cubic_tangent_kernel
#print axioms ArithmeticJets.FueterPolya.cubic_hessian_zero
#print axioms ArithmeticJets.FueterPolya.cubic_not_injective
#print axioms ArithmeticJets.FueterPolya.rational_injection_degree
#print axioms ArithmeticJets.FueterPolya.no_pairing_iff_degree_four

-- Comparison of the exact rational injectivity thresholds
#print axioms FueterPolyaConjecture.kappa10_seed
#print axioms FueterPolyaConjecture.kappa2_lower
#print axioms FueterPolyaConjecture.kappa22_seed
#print axioms FueterPolyaConjecture.tower_mono
#print axioms FueterPolyaConjecture.blockSize_lower
#print axioms FueterPolyaConjecture.constantZero_tower
#print axioms FueterPolyaConjecture.kappa37_lower
#print axioms FueterPolyaConjecture.sumOfTwoBounds_lower
#print axioms FueterPolyaConjecture.termsConst_lower
#print axioms FueterPolyaConjecture.kappa41_tower
#print axioms FueterPolyaConjecture.tower_le_termsConst
#print axioms FueterPolyaConjecture.rational_injectivity_of_explicit
#print axioms FueterPolyaConjecture.rationalCase_iff_of_explicit

-- Explicit parity cutoffs for integral characteristic roots (#69)
#print axioms ArithmeticJets.RealSign.sign_tests
#print axioms ArithmeticJets.RealSign.zero_test
#print axioms ArithmeticJets.RealSign.block_growth
#print axioms ArithmeticJets.RealSign.ratio_growth
#print axioms ArithmeticJets.RealSign.sum_dominated
#print axioms ArithmeticJets.RealSign.sum_sign
#print axioms ArithmeticJets.RealSign.separated_sign
#print axioms ArithmeticJets.RealSign.signs_bound
#print axioms ArithmeticJets.RealSign.torsion_lower
#print axioms ArithmeticJets.RealSign.period_two
#print axioms ArithmeticJets.RealSign.zeros_bound
#print axioms ArithmeticJets.RealSign.same_sign
#print axioms ArithmeticJets.RealSign.stable_of_growth
#print axioms ArithmeticJets.RealSign.explicit_tests
#print axioms ArithmeticJets.RealSign.integer_projection
#print axioms ArithmeticJets.RealSign.integer_separated
#print axioms ArithmeticJets.RealSign.collect_separated
#print axioms ArithmeticJets.RealSign.recurrence_height
#print axioms ArithmeticJets.RealSign.integer_root_bound
#print axioms ArithmeticJets.RealSign.pair_root_bound
#print axioms ArithmeticJets.RealSign.integer_expansion
#print axioms ArithmeticJets.RealSign.integer_parities
#print axioms ArithmeticJets.RealSign.integer_stable
#print axioms ArithmeticJets.RealSign.finite_tests
#print axioms ArithmeticJets.RealSign.integer_explicit

-- Sign and zero tests for a simple real spectrum (#69)
#print axioms ArithmeticJets.RealSign.real_charpoly
#print axioms ArithmeticJets.RealSign.real_charpoly_degree
#print axioms ArithmeticJets.RealSign.real_enumeration
#print axioms ArithmeticJets.RealSign.real_factorization
#print axioms ArithmeticJets.RealSign.spectrum_height
#print axioms ArithmeticJets.RealSign.nonzero_spectrum_product
#print axioms ArithmeticJets.RealSign.IntegralAction.eval
#print axioms ArithmeticJets.RealSign.IntegralAction.difference
#print axioms ArithmeticJets.RealSign.root_action
#print axioms ArithmeticJets.RealSign.spectrum_products
#print axioms ArithmeticJets.RealSign.opposite_entries
#print axioms ArithmeticJets.RealSign.ordered_height_product
#print axioms ArithmeticJets.RealSign.spectrum_gap
#print axioms ArithmeticJets.RealSign.spectrum_norm
#print axioms ArithmeticJets.RealSign.charMoment_derivative
#print axioms ArithmeticJets.RealSign.charMoment_vanish
#print axioms ArithmeticJets.RealSign.charMoment_project
#print axioms ArithmeticJets.RealSign.charMoment_height
#print axioms ArithmeticJets.RealSign.spectrum_numerator
#print axioms ArithmeticJets.RealSign.parityNum_eval
#print axioms ArithmeticJets.RealSign.oppositeNum_eval
#print axioms ArithmeticJets.RealSign.parityNum_bound
#print axioms ArithmeticJets.RealSign.oppositeNum_bound
#print axioms ArithmeticJets.RealSign.grouped_cases
#print axioms ArithmeticJets.RealSign.spectrum_collect
#print axioms ArithmeticJets.RealSign.projected_lower
#print axioms ArithmeticJets.RealSign.amplitude_bounds
#print axioms ArithmeticJets.RealSign.real_separated
#print axioms ArithmeticJets.RealSign.real_parity_sign
#print axioms ArithmeticJets.RealSign.real_stable
#print axioms ArithmeticJets.RealSign.realCutoff_le
#print axioms ArithmeticJets.RealSign.real_explicit
#print axioms ArithmeticJets.RealSign.scan_spec
#print axioms ArithmeticJets.RealSign.scanTests_correct
#print axioms ArithmeticJets.RealSign.realTests_correct

-- Zilber–Pink Model-Height Reductions & Abelian/Semiabelian Height Bridges (#195)
#print axioms ArithmeticJets.AckermannPrimrec.primrec_ack_slice
#print axioms ArithmeticJets.AckermannPrimrec.primrec_iterate_const
#print axioms ZilberPinkHeights.PureShimuraBounds.Small.mono
#print axioms ZilberPinkHeights.PureShimuraBounds.Index.mono
#print axioms ZilberPinkHeights.PureShimuraBounds.SizeAtMost.mono
#print axioms ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers.mono
#print axioms ZilberPinkHeights.PureShimuraBounds.ProjectiveModel.mono
#print axioms ZilberPinkHeights.PureShimuraBounds.iteratedTower_eq_tower
#print axioms ZilberPinkHeights.PureShimuraBounds.primrec_iteratedTower
#print axioms ZilberPinkHeights.PureShimuraBounds.computable_iteratedTower
#print axioms ZilberPinkHeights.PureShimuraBounds.primrec_towerBound
#print axioms ZilberPinkHeights.PureShimuraBounds.computable_towerBound
#print axioms ZilberPinkHeights.PureShimuraBounds.primrec_ackermannBound
#print axioms ZilberPinkHeights.PureShimuraBounds.computable_ackermannBound
#print axioms ZilberPinkHeights.PureShimuraBounds.primrec_ackermannBound_iter12
#print axioms ZilberPinkHeights.PureShimuraBounds.computable_ackermannBound_iter12
#print axioms ZilberPinkHeights.MixedShimuraBounds.HeightAtMost.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Small.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Index.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Index.toArithmetic
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.SizeAtMost.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.AlgebraicOfSize.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.Model.mono
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.primrec_ackermannBound
#print axioms ZilberPinkHeights.MixedShimuraBounds.Models.computable_ackermannBound
#print axioms ZilberPinkHeights.ConjectureBridge.isForm_ofConjecture_iff
#print axioms ZilberPinkHeights.ConjectureBridge.closed_ofConjecture_iff
#print axioms ZilberPinkHeights.ConjectureBridge.subvariety_ofConjecture_iff
#print axioms ZilberPinkHeights.ConjectureBridge.chains_ofConjecture_eq
#print axioms ZilberPinkHeights.ConjectureBridge.krullDimension_ofConjecture_eq
#print axioms ZilberPinkHeights.ConjectureBridge.defect_ofConjecture_eq
#print axioms ZilberPinkHeights.ConjectureBridge.optimal_ofConjecture_iff
#print axioms ZilberPinkHeights.ConjectureBridge.modelHeights_imp_closed_optFinite
#print axioms ZilberPinkHeights.ConjectureBridge.modelHeights_imp_pure_optFinite
#print axioms ZilberPinkHeights.ConjectureBridge.modelHeights_imp_pure_atypFinite
#print axioms ZilberPinkHeights.ConjectureBridge.statement_imp_pure_zilberPink
#print axioms ZilberPinkHeights.ConjectureBridge.exists_small_datum
#print axioms ZilberPinkHeights.ConjectureBridge.heights_imp_exists_level_model_optFinite
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Neron.DegreeBelow.mono
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually.mono
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Dual.conductorDiscrLog_nonneg
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Dual.forAllVarieties_mainTerm_antitone
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Dual.ForAllVarieties.mono_const
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith.mono
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.bounds_upward_closed
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith.mono
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.degreeBelow_set_eq_Ici
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.degreeBelow_model_iff
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.isLeast_degreeBelow
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.sInf_degreeBelow_eq
#print axioms HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.degreeBelow_of_stable
#print axioms HeightConjecture.primrec_heightConjectureConst
#print axioms HeightConjecture.computable_heightConjectureConst

-- Explicit Skolem and Szpiro constants
#print axioms ArithmeticJets.ExplicitBounds.primrec_pow
#print axioms ArithmeticJets.ExplicitBounds.primrec_tower
#print axioms ArithmeticJets.ExplicitBounds.primrec_factorial
#print axioms ArithmeticJets.ExplicitBounds.primrec_skolemExplicit
#print axioms ArithmeticJets.ExplicitBounds.computable_skolemExplicit
#print axioms ArithmeticJets.ExplicitBounds.primrec_szpiroFieldSharpConst
#print axioms ArithmeticJets.ExplicitBounds.computable_szpiroFieldSharpConst

-- First zeros of eventually periodic zero sets
#print axioms ArithmeticJets.ExplicitBounds.orbit_zero_backstep
#print axioms ArithmeticJets.ExplicitBounds.skolemBound_of_periodic
#print axioms ArithmeticJets.ExplicitBounds.skolemBound_explicit_of_periodic

-- Skolem list evaluation and zero-set algorithms
#print axioms ArithmeticJets.ExplicitBounds.primrec_natAbs
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_toNat
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_neg_toNat
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_sub_nat
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_add
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_mul
#print axioms ArithmeticJets.ExplicitBounds.recDot_eq_sum
#print axioms ArithmeticJets.ExplicitBounds.stateView_semiconj
#print axioms ArithmeticJets.ExplicitBounds.recSeqList_eq_iterate
#print axioms ArithmeticJets.ExplicitBounds.primrec_int_list_sum
#print axioms ArithmeticJets.ExplicitBounds.primrec_recDot
#print axioms ArithmeticJets.ExplicitBounds.primrec_recListStep
#print axioms ArithmeticJets.ExplicitBounds.primrec_recSeqList
#print axioms ArithmeticJets.ExplicitBounds.zeroTable_spec
#print axioms ArithmeticJets.ExplicitBounds.primrec_zeroTable
#print axioms ArithmeticJets.ExplicitBounds.primrec_inputHeight
#print axioms ArithmeticJets.ExplicitBounds.inputHeight_bounds
#print axioms ArithmeticJets.ExplicitBounds.skolemDecidable_of_bound
#print axioms ArithmeticJets.ExplicitBounds.skolemZeroSet_of_periodic
#print axioms ArithmeticJets.ExplicitBounds.primrec_skolemPeriod
#print axioms ArithmeticJets.ExplicitBounds.skolem_algorithms_of_periodic

-- List sign decisions and the two remaining Skolem estimates
#print axioms ArithmeticJets.ExplicitBounds.listRecurrence_initial
#print axioms ArithmeticJets.ExplicitBounds.listRecurrence_window
#print axioms ArithmeticJets.ExplicitBounds.list_linear
#print axioms ArithmeticJets.ExplicitBounds.IsLinearRecurrence.eq_recSeqList
#print axioms ArithmeticJets.ExplicitBounds.listRecurrence_eq_recSeqList
#print axioms ArithmeticJets.ExplicitBounds.primrec_signsExplicit
#print axioms ArithmeticJets.ExplicitBounds.positivityDecision_of_finite
#print axioms ArithmeticJets.ExplicitBounds.skolemStatement_iff

-- ShafarevichAndEffectiveCurves (Issue #196)
#print axioms ShafarevichVarieties.log_absNorm_nonneg
#print axioms ShafarevichVarieties.log_abs_discr_nonneg
#print axioms ShafarevichVarieties.one_le_cond
#print axioms ShafarevichVarieties.cond_pos
#print axioms ShafarevichVarieties.szpiro_iff_exists_szpiroWith
#print axioms ShafarevichVarieties.count_iff_exists_countWith
#print axioms ShafarevichVarieties.two_mul_finrank_pow_mono
#print axioms ShafarevichVarieties.SzpiroWith.mono
#print axioms ShafarevichVarieties.CountWith.mono
#print axioms ShafarevichVarieties.SameModel.refl
#print axioms ShafarevichVarieties.SameModel.symm
#print axioms ShafarevichVarieties.SameModel.trans
#print axioms ShafarevichVarieties.Isomorphic.symm
#print axioms ShafarevichVarieties.Isomorphic.refl_of_isFunctionField
#print axioms ShafarevichVarieties.Birational.symm
#print axioms ShafarevichVarieties.Birational.refl_of_isFunctionField
#print axioms ShafarevichVarieties.ideal_map_mvPolynomial_algebraMap_self
#print axioms ShafarevichVarieties.isomorphic_imp_birational
#print axioms ShafarevichVarieties.isMinimalSurface_imp_general_and_rigid
#print axioms ShafarevichVarieties.birational_finset_of_rigid_isomorphic
#print axioms ShafarevichVarieties.minimalSurface_birational_of_rigid_isomorphic
#print axioms EffectiveShafarevich.one_le_conductorSize
#print axioms EffectiveShafarevich.conductorSize_pos
#print axioms EffectiveShafarevich.HasPlaneModel.mono
#print axioms EffectiveShafarevich.SmallModel.mono
#print axioms EffectiveShafarevich.computable_ack28_shift
#print axioms EffectiveShafarevich.primrec_ack_section
#print axioms EffectiveShafarevich.primrec_ack28_shift
#print axioms EffectiveShafarevich.absoluteLogHeight_nonneg
#print axioms EffectiveShafarevich.absoluteLogHeight_zero
#print axioms EffectiveShafarevich.coeff_absoluteLogHeight_le_max
#print axioms EffectiveShafarevich.coeff_logHeight₁_le_of_sum_le
#print axioms EffectiveShafarevich.fin2_finsupp_sum_eq
#print axioms EffectiveShafarevich.coeff_eq_zero_of_totalDegree_le
#print axioms EffectiveShafarevich.finite_bivariate_of_totalDegree_and_height_le
#print axioms EffectiveShafarevich.qualitative_shafarevich_of_smallModel
#print axioms EffectiveShafarevich.qualitative_shafarevich_fixed_genus_of_smallModel
#print axioms EffectiveShafarevich.qualitative_shafarevich_of_statement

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

-- TorsionAndSzpiroReductions (Issue #215)
#print axioms TorsionConjecture.isCM_iff_cmConjugation
#print axioms TorsionConjecture.isCM_of_isOfFinOrder
#print axioms TorsionConjecture.isCM_of_mem_totallyReal_or_cmField
#print axioms TorsionConjecture.cmFieldProperties_holds
#print axioms TorsionConjecture.torsionConjecture_statement_iff
#print axioms TorsionConjecture.TorsionPoints.arithmeticAction_refl
#print axioms TorsionConjecture.TorsionPoints.arithmeticAction_trans
#print axioms TorsionConjecture.TorsionPoints.arithmeticAction_baseChangePoint
#print axioms TorsionConjecture.TorsionPoints.TorsionCM.mono
#print axioms TorsionConjecture.TorsionPoints.bound_mono
#print axioms TorsionConjecture.primrec_ack_section
#print axioms TorsionConjecture.primrec₂_bound
#print axioms TorsionConjecture.computable₂_bound
#print axioms SzpiroConjecture.tower_eq_explicitBounds
#print axioms SzpiroConjecture.sharpConstant_eq_explicitBounds
#print axioms SzpiroConjecture.szpiroFieldSharpConst_eq_explicitBounds
#print axioms SzpiroConjecture.primrec₂_tower
#print axioms SzpiroConjecture.computable₂_tower
#print axioms SzpiroConjecture.primrec_integerConstant
#print axioms SzpiroConjecture.computable_integerConstant
#print axioms SzpiroConjecture.primrec₂_sharpConstant
#print axioms SzpiroConjecture.computable₂_sharpConstant
#print axioms SzpiroConjecture.primrec_szpiroIndex
#print axioms SzpiroConjecture.primrec₂_szpiroFieldSharpConst_sharp
#print axioms SzpiroConjecture.constantComputable_holds
#print axioms SzpiroConjecture.szpiroConjecture_statement_iff
#print axioms SzpiroConjecture.ConductorCount.KodairaSymbol.one_le_componentCount
#print axioms SzpiroConjecture.ConductorCount.KodairaSymbol.componentCount_eq_one_iff
#print axioms SzpiroConjecture.ConductorCount.oggValues_le_disc_valuation
#print axioms SzpiroConjecture.ConductorCount.conductorExponent_le_of_tateForm
#print axioms SzpiroConjecture.ConductorCount.conductorExponent_eq_zero_of_good_tateForm
#print axioms SzpiroConjecture.ConductorCount.conductorExponent_le_one_of_multiplicative_tateForm
#print axioms SzpiroConjecture.Corollaries.condExp_le_two
#print axioms SzpiroConjecture.Corollaries.condExp_eq_zero_iff
#print axioms SzpiroConjecture.Corollaries.condExp_le_two_mul_minDiscOrd
#print axioms SzpiroConjecture.Corollaries.log_absNorm_nonneg
#print axioms SzpiroConjecture.Corollaries.logMinDisc_nonneg
#print axioms SzpiroConjecture.Corollaries.logTameCond_nonneg
#print axioms SzpiroConjecture.Corollaries.logTameCond_le_two_mul_logMinDisc
#print axioms SzpiroConjecture.self_le_tower
#print axioms SzpiroConjecture.tower_add
#print axioms SzpiroConjecture.tower_mono_right
#print axioms SzpiroConjecture.tower_mono
#print axioms SzpiroConjecture.sharpConstant_mono
#print axioms SzpiroConjecture.sharpConstant_le_szpiroFieldSharpConst
#print axioms SzpiroConjecture.SzpiroFieldSharpWith.mono
#print axioms SzpiroConjecture.primrec₂_sharpOverFieldConst
#print axioms SzpiroConjecture.computable₂_sharpOverFieldConst
#print axioms SzpiroConjecture.factorial_le_self_pow
#print axioms SzpiroConjecture.four_mul_le_two_pow
#print axioms SzpiroConjecture.sharpOverField_inner_le_tower3
#print axioms SzpiroConjecture.sharpOverFieldConst_le_szpiroConst
#print axioms SzpiroConjecture.szpiroFieldSharpWith_iff_sharp
#print axioms SzpiroConjecture.overField_of_sharpFieldConst
#print axioms SzpiroConjecture.overField_of_szpiroConjectureSharp
#print axioms SzpiroConjecture.overField_of_generalisedSzpiroSharp

-- ============================================================================
-- Part II: Flagship Proven Achievements (`Achievements.lean`, 31 propositions)
-- ============================================================================

-- Achievement 1: Arakelov Bost–Harder–Narasimhan Jet Slopes & Volume Cancellation
#print axioms ArithmeticJets.Achievements.arakelov_slope_eq_neg_log_transition
#print axioms ArithmeticJets.Achievements.arakelov_degree_telescopes
#print axioms ArithmeticJets.Achievements.harder_narasimhan_polygon_piecewise_slope
#print axioms ArithmeticJets.Achievements.arakelov_two_species_volume_cancellation

-- Achievement 2: `ℚ(√101)` Unimodular Basis `10×` Minimum Separation
#print axioms ArithmeticJets.Achievements.q101_unimodular_det
#print axioms ArithmeticJets.Achievements.q101_unimodular_inv
#print axioms ArithmeticJets.Achievements.q101_L1_iff_mod101
#print axioms ArithmeticJets.Achievements.q101_basis0_min_sup_norm_one
#print axioms ArithmeticJets.Achievements.q101_basis1_min_sup_norm_ten

-- Achievement 3: Hasse–Schmidt Trinomial Dead-Zone Barrier for `deg P > N/2`
#print axioms ArithmeticJets.Achievements.hasse_schmidt_trinomial_dead_zone
#print axioms ArithmeticJets.Achievements.hasse_schmidt_dead_zone_nontrivial

-- Achievement 4: Depth-1 `ℤ` Non-Polynomial Jet vs Depth-2 `ℤ[X]` Collapse
#print axioms ArithmeticJets.Achievements.twentyFour_dvd_four_consecutive
#print axioms ArithmeticJets.Achievements.mul_two_jetBinom4
#print axioms ArithmeticJets.Achievements.jetBinom4_isJet
#print axioms ArithmeticJets.Achievements.fourthDiff_poly_dvd_twentyFour
#print axioms ArithmeticJets.Achievements.jetBinom4_not_int_poly
#print axioms ArithmeticJets.Achievements.depth2_zx_kills_nonpoly_binom4

-- Achievement 5: Variational Near-Critical Rigidity Constants `C_*(4)` & `C_*(2)`
#print axioms ArithmeticJets.Achievements.variational_k4_min
#print axioms ArithmeticJets.Achievements.variational_k2_min

-- Local pole threshold and holomorphic submeans
#print axioms ArithmeticJets.CG.radial_endpoint
#print axioms ArithmeticJets.CG.radial_integrable_iff
#print axioms ArithmeticJets.CG.radial_pole_iff
#print axioms ArithmeticJets.CG.log_norm_le_circleAverage
#print axioms ArithmeticJets.CG.scaled_log_le_rpow
#print axioms ArithmeticJets.CG.norm_rpow_le_circleAverage
#print axioms ArithmeticJets.CG.norm_rpow_le_lineAverage
#print axioms ArithmeticJets.CG.mem_of_polydiskIn
#print axioms ArithmeticJets.CG.continuous_torusAverage
#print axioms ArithmeticJets.CG.norm_rpow_le_torusAverage

-- Achievement 6: Carlson–Griffiths Uniformity vs Unweighted Puncture Divergence
#print axioms ArithmeticJets.Achievements.cgRadialPrimitive_hasDerivAt
#print axioms ArithmeticJets.Achievements.unweightedRadialPrimitive_hasDerivAt
#print axioms ArithmeticJets.Achievements.carlson_griffiths_uniform_bound
#print axioms ArithmeticJets.Achievements.unweighted_puncture_diverges

-- Achievement 7: Cauchy–Mirimanoff Flag Attainment & Rational Exceptional Cubic
#print axioms ArithmeticJets.Achievements.exceptional_cubic_parametrization
#print axioms ArithmeticJets.Achievements.exceptional_cubic_outside_boundary
#print axioms ArithmeticJets.Achievements.cauchy_mirimanoff_poly_roots
#print axioms ArithmeticJets.Achievements.cauchy_mirimanoff_flag_exact_and_slack

-- Achievement 8: Critical-Line Phase Alignment & Extended All-`k` LCM RH Base Cases
#print axioms ArithmeticJets.Achievements.critical_line_pair_neg_at_zero
#print axioms ArithmeticJets.Achievements.three_fifths_lt_log_two
#print axioms ArithmeticJets.Achievements.lcm_rh_cubic_cases_five_to_eight
#print axioms ArithmeticJets.Achievements.lcm_rh_cubic_cases_one_to_eight

-- Quadratics on the full integer lattice
#print axioms ArithmeticJets.FueterPolya.anisotropic_prime
#print axioms ArithmeticJets.FueterPolya.anisotropic_square_dvd
#print axioms ArithmeticJets.FueterPolya.missing_norm_progression
#print axioms ArithmeticJets.FueterPolya.nonneg_quad_coeff
#print axioms ArithmeticJets.FueterPolya.positive_lead_misses
#print axioms ArithmeticJets.FueterPolya.nonnegative_quadratic_misses
#print axioms ArithmeticJets.FueterPolya.integer_quad_collision
#print axioms ArithmeticJets.FueterPolya.integer_quadratic_form
#print axioms ArithmeticJets.FueterPolya.integer_quad_not_onto_nat
#print axioms ArithmeticJets.FueterPolya.integer_quad_no_pairing

-- Lifting collisions at three
#print axioms ArithmeticJets.FueterPolya.odd_pow_mod_three
#print axioms ArithmeticJets.FueterPolya.three_dvd_pow_gap
#print axioms ArithmeticJets.FueterPolya.three_gap_descent
#print axioms ArithmeticJets.FueterPolya.first_pair_descent
#print axioms ArithmeticJets.FueterPolya.second_pair_descent
#print axioms ArithmeticJets.FueterPolya.three_collision_size
#print axioms ArithmeticJets.FueterPolya.three_gap_shift

-- Uniform collision bound for all odd exponents
#print axioms ArithmeticJets.FueterPolya.second_dominates_four
#print axioms ArithmeticJets.FueterPolya.two_step_gap
#print axioms ArithmeticJets.FueterPolya.untied_span
#print axioms ArithmeticJets.FueterPolya.three_step_four
#print axioms ArithmeticJets.FueterPolya.gap_log_four
#print axioms ArithmeticJets.FueterPolya.tied_second_large
#print axioms ArithmeticJets.FueterPolya.first_untied_four
#print axioms ArithmeticJets.FueterPolya.collision_log_four
#print axioms ArithmeticJets.FueterPolya.offLines_log_four
#print axioms ArithmeticJets.FueterPolya.injective_iff_log_four
#print axioms FueterPolyaExplicit.statement_iff_log_four

-- Squared center congruences
#print axioms ArithmeticJets.FueterPolya.center_cube_dvd
#print axioms ArithmeticJets.FueterPolya.three_dvd_proportional_gap
#print axioms ArithmeticJets.FueterPolya.proportional_center_square
#print axioms ArithmeticJets.FueterPolya.opposite_mod_three
#print axioms ArithmeticJets.FueterPolya.center_sum_lift
#print axioms ArithmeticJets.FueterPolya.consecutive_center_lift
#print axioms ArithmeticJets.FueterPolya.consecutive_maximum_residue
#print axioms ArithmeticJets.FueterPolya.small_height_three_square

-- Rational collisions of odd powers
#print axioms ArithmeticJets.FueterPolya.power_gap
#print axioms ArithmeticJets.FueterPolya.power_span
#print axioms ArithmeticJets.FueterPolya.collision_gap
#print axioms ArithmeticJets.FueterPolya.exponent_le_log
#print axioms ArithmeticJets.FueterPolya.collision_size
#print axioms ArithmeticJets.FueterPolya.pow_ne_three
#print axioms ArithmeticJets.FueterPolya.eq_zero_of_pow_eq_three_mul_pow
#print axioms ArithmeticJets.FueterPolya.offLines_iff_first
#print axioms ArithmeticJets.FueterPolya.offLines_iff_ne
#print axioms ArithmeticJets.FueterPolya.injective_iff_no_offLines
#print axioms ArithmeticJets.FueterPolya.primitive_coordinates
#print axioms ArithmeticJets.FueterPolya.offLines_integer_collision
#print axioms ArithmeticJets.FueterPolya.offLines_height
#print axioms ArithmeticJets.FueterPolya.injective_iff_height_bound
#print axioms FueterPolyaExplicit.statement_iff_height_bound
#print axioms ArithmeticJets.FueterPolya.height_budget
#print axioms ArithmeticJets.FueterPolya.exponent_budget
#print axioms ArithmeticJets.FueterPolya.exponent_lt_ceiling
#print axioms ArithmeticJets.FueterPolya.eventual_injectivity
#print axioms ArithmeticJets.FueterPolya.height_le_radius
#print axioms ArithmeticJets.FueterPolya.injective_iff_box
#print axioms ArithmeticJets.FueterPolya.explicit_iff_box

-- Short witnesses for the signed prime boxes
#print axioms ArithmeticJets.FueterPolya.short_odd_ratio_dvd
#print axioms ArithmeticJets.FueterPolya.boxCert_sound
#print axioms ArithmeticJets.FueterPolya.boxRows_sound
#print axioms ArithmeticJets.FueterPolya.short_determinant_impossible
#print axioms ArithmeticJets.FueterPolya.separates_box_of_cert
#print axioms ArithmeticJets.FueterPolya.separates_box_seven
#print axioms ArithmeticJets.FueterPolya.small_box_witness
#print axioms ArithmeticJets.FueterPolya.separates_box_thousand

-- Reflected differences and individual search radii
#print axioms ArithmeticJets.FueterPolya.mem_positiveGaps
#print axioms ArithmeticJets.FueterPolya.positiveGaps_card_le
#print axioms ArithmeticJets.FueterPolya.gapTest_iff
#print axioms ArithmeticJets.FueterPolya.exceptional_box_failure
#print axioms ArithmeticJets.FueterPolya.separates_gapTest
#print axioms ArithmeticJets.FueterPolya.exceptional_not_gapTest
#print axioms ArithmeticJets.FueterPolya.separates_iff_gapTests
#print axioms ArithmeticJets.FueterPolya.injective_iff_differenceSearch
#print axioms ArithmeticJets.FueterPolya.explicit_iff_differenceSearch

-- Local flag costs and path inequalities
#print axioms ArithmeticJets.Flags.weight_multiples
#print axioms ArithmeticJets.Flags.weight_scaled
#print axioms ArithmeticJets.Flags.path_step
#print axioms ArithmeticJets.Flags.path_ordered
#print axioms ArithmeticJets.Flags.path_B_start
#print axioms ArithmeticJets.Flags.path_C_start
#print axioms ArithmeticJets.Flags.path_end
#print axioms ArithmeticJets.Flags.cubic_identity
#print axioms ArithmeticJets.Flags.degree_seven_factor
#print axioms ArithmeticJets.Flags.cubic_counts
#print axioms ArithmeticJets.Flags.cubic_counts_three
#print axioms ArithmeticJets.Flags.excess_zero_iff

-- Primes dividing the common value but missing the determinant
#print axioms ArithmeticJets.FueterPolya.value_cross_eq
#print axioms ArithmeticJets.FueterPolya.value_cross_dvd
#print axioms ArithmeticJets.FueterPolya.escape_units
#print axioms ArithmeticJets.FueterPolya.escape_small_indices
#print axioms ArithmeticJets.FueterPolya.value_pair_units
#print axioms ArithmeticJets.FueterPolya.value_three_once
#print axioms ArithmeticJets.FueterPolya.value_determinant_lift
#print axioms ArithmeticJets.FueterPolya.value_dvd_of_local
#print axioms ArithmeticJets.FueterPolya.order_of_escape_prime
#print axioms ArithmeticJets.FueterPolya.escape_three_pow
#print axioms ArithmeticJets.FueterPolya.value_prime_bound
#print axioms ArithmeticJets.FueterPolya.value_prime_outside
#print axioms ArithmeticJets.FueterPolya.value_dvd_exponent_det
#print axioms ArithmeticJets.FueterPolya.value_det_ne
#print axioms ArithmeticJets.FueterPolya.large_value_prime

-- Center and height inequalities for proportional collisions
#print axioms ArithmeticJets.FueterPolya.centeredGap_even
#print axioms ArithmeticJets.FueterPolya.centeredGap_deriv
#print axioms ArithmeticJets.FueterPolya.centeredGap_strict
#print axioms ArithmeticJets.FueterPolya.even_strict_center
#print axioms ArithmeticJets.FueterPolya.even_center_mono
#print axioms ArithmeticJets.FueterPolya.center_average
#print axioms ArithmeticJets.FueterPolya.proportional_centers
#print axioms ArithmeticJets.FueterPolya.proportional_separation
#print axioms ArithmeticJets.FueterPolya.oriented_power_sum
#print axioms ArithmeticJets.FueterPolya.proportional_dominance
#print axioms ArithmeticJets.FueterPolya.gap_log_three
#print axioms ArithmeticJets.FueterPolya.proportional_height
#print axioms ArithmeticJets.FueterPolya.prime_collision_height
#print axioms ArithmeticJets.FueterPolya.consecutive_maxima
#print axioms ArithmeticJets.FueterPolya.first_pair_prime_gap
#print axioms ArithmeticJets.FueterPolya.proportional_geom_eq
#print axioms ArithmeticJets.FueterPolya.common_pow_dvd_geom
#print axioms ArithmeticJets.FueterPolya.not_pow_dvd_geom_sum
#print axioms ArithmeticJets.FueterPolya.proportional_coprime
#print axioms ArithmeticJets.FueterPolya.proportional_gcd_eq
#print axioms ArithmeticJets.FueterPolya.dvd_max_of_gap
#print axioms ArithmeticJets.FueterPolya.consecutive_gap_unit
#print axioms ArithmeticJets.FueterPolya.consecutive_gap_odd
#print axioms ArithmeticJets.FueterPolya.small_height_gap_odd

-- Uniform complex conjugation for roots of unity and number subfields
#print axioms ArithmeticJets.CMConjugation.isCM_of_isOfFinOrder
#print axioms ArithmeticJets.CMConjugation.isCM_map
#print axioms ArithmeticJets.CMConjugation.cmFieldProperties

-- Weighted LCM minima at prime-power crossings
#print axioms ArithmeticJets.LcmCrossings.sqrt_support
#print axioms ArithmeticJets.LcmCrossings.target_support
#print axioms ArithmeticJets.LcmCrossings.slack_step
#print axioms ArithmeticJets.LcmCrossings.log_lcm_step
#print axioms ArithmeticJets.LcmCrossings.primePower_of_crosses
#print axioms ArithmeticJets.LcmCrossings.crosses_of_local_min
#print axioms ArithmeticJets.LcmCrossings.interval_min
#print axioms ArithmeticJets.LcmCrossings.failure_witness
#print axioms ArithmeticJets.LcmCrossings.all_iff_crossings

-- Unconditional cofinal positivity and prime-power crossing equivalence for weighted LCM sums
#print axioms ArithmeticJets.LcmCrossingsCofinal.log_four_lt_three_halves
#print axioms ArithmeticJets.LcmCrossingsCofinal.log_eight_thirds_lt_one
#print axioms ArithmeticJets.LcmCrossingsCofinal.log_two_lt_three_quarters
#print axioms ArithmeticJets.LcmCrossingsCofinal.one_lt_log_three
#print axioms ArithmeticJets.LcmCrossingsCofinal.log_three_lt_five_quarters
#print axioms ArithmeticJets.LcmCrossingsCofinal.psi_lt_three_mul
#print axioms ArithmeticJets.LcmCrossingsCofinal.psi_nat_le_three_mul
#print axioms ArithmeticJets.LcmCrossingsCofinal.weightedF_eq_sum_max
#print axioms ArithmeticJets.LcmCrossingsCofinal.weightedF_mono
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_Ico_mul_two_add_one
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_vonMangoldt_mul_sub_sq_eq
#print axioms ArithmeticJets.LcmCrossingsCofinal.weightedF_le_two_mul
#print axioms ArithmeticJets.LcmCrossingsCofinal.neg_four_thirds_mul_le_errE
#print axioms ArithmeticJets.LcmCrossingsCofinal.slack_eq_sq_mul_sqrt_sub_errE
#print axioms ArithmeticJets.LcmCrossingsCofinal.sqrt_sub_two_thirds_le_errE_of_all_nonpos
#print axioms ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_of_eq
#print axioms ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_finset_sum
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiKernel_of_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiKernel_of_not_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiDeriv_of_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiDeriv_of_not_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_phiBranch
#print axioms ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_phiKernel
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiPot_eq_sum_Icc
#print axioms ArithmeticJets.LcmCrossingsCofinal.hasDerivAt_altPotH
#print axioms ArithmeticJets.LcmCrossingsCofinal.phiKernel_div_nat
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_phiPot_div_eq_psiLog
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_Icc_two_mul_pair
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_alt_harmonic_eq_tail
#print axioms ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_eq_closed
#print axioms ArithmeticJets.LcmCrossingsCofinal.le_of_hasDerivAt_nonneg
#print axioms ArithmeticJets.LcmCrossingsCofinal.abs_antideriv_sub_trapezoid_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_trapezoid_Ico
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_telescoping_Ico
#print axioms ArithmeticJets.LcmCrossingsCofinal.abs_sum_sub_antideriv_of_deriv_mono
#print axioms ArithmeticJets.LcmCrossingsCofinal.abs_sum_sub_antideriv_of_deriv_anti
#print axioms ArithmeticJets.LcmCrossingsCofinal.harmonic_tail_bound
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_log_trapezoid_bound
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_log_sq_trapezoid_bound
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_sq_mul_log_trapezoid_bound
#print axioms ArithmeticJets.LcmCrossingsCofinal.psiLog_approx_bound
#print axioms ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_upper_linear
#print axioms ArithmeticJets.LcmCrossingsCofinal.sum_clamped_odd_intervals_le
#print axioms ArithmeticJets.LcmCrossingsCofinal.oddIntervalSum_lower_of_all_nonpos
#print axioms ArithmeticJets.LcmCrossingsCofinal.exists_pos_slack_in_Icc
#print axioms ArithmeticJets.LcmCrossingsCofinal.cofinal_pos_slack
#print axioms ArithmeticJets.LcmCrossingsCofinal.unconditional_failure_witness_lt_64_sq
#print axioms ArithmeticJets.LcmCrossingsCofinal.all_pos_slack_iff_crossings_unconditional

-- Theory Roadmap #1: Hankel rank bootstrap, mod-p period collapse, and 0.4832 matrix certificate
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_apply
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_add
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_const_mul
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_sum
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_choose_succ
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_choose_of_lt
#print axioms ArithmeticJets.HankelRigidity.newton_forward_expansion
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_congr
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_eq_zero_of_window
#print axioms ArithmeticJets.HankelRigidity.finite_poly_iff
#print axioms ArithmeticJets.HankelRigidity.shiftEval_add
#print axioms ArithmeticJets.HankelRigidity.shiftEval_monomial
#print axioms ArithmeticJets.HankelRigidity.shiftEval_one
#print axioms ArithmeticJets.HankelRigidity.shiftEval_X
#print axioms ArithmeticJets.HankelRigidity.shiftEval_neg
#print axioms ArithmeticJets.HankelRigidity.shiftEval_sub
#print axioms ArithmeticJets.HankelRigidity.shiftEval_mul
#print axioms ArithmeticJets.HankelRigidity.shiftEval_X_sub_one_pow
#print axioms ArithmeticJets.HankelRigidity.shiftEval_X_pow_sub_one
#print axioms ArithmeticJets.HankelRigidity.map_shiftEval
#print axioms ArithmeticJets.HankelRigidity.shiftEval_eq_zero_of_support
#print axioms ArithmeticJets.HankelRigidity.period_collapse
#print axioms ArithmeticJets.HankelRigidity.period_collapse_full_window
#print axioms ArithmeticJets.HankelRigidity.fwdDiff_iterate_eq_signed_sum
#print axioms ArithmeticJets.HankelRigidity.binomDiffMatrix_det
#print axioms ArithmeticJets.HankelRigidity.binomDiffMatrix_mul_hankel_last
#print axioms ArithmeticJets.HankelRigidity.hankel_det_eq_zero_of_fwdDiff_zero
#print axioms ArithmeticJets.HankelRigidity.hankel_minor_dvd
#print axioms ArithmeticJets.HankelRigidity.prod_primes_dvd_of_forall_dvd
#print axioms ArithmeticJets.HankelRigidity.crt_rigidity
#print axioms ArithmeticJets.HankelRigidity.lambda_mat_two_gt

-- FiniteRigidityBootstrap
#print axioms ArithmeticJets.FiniteRigidityBootstrap.shiftEval_finset_sum
#print axioms ArithmeticJets.FiniteRigidityBootstrap.boxDiffPoly_props
#print axioms ArithmeticJets.FiniteRigidityBootstrap.pigeonhole_int_recurrence
#print axioms ArithmeticJets.FiniteRigidityBootstrap.pigeonhole_mod_primorial_recurrence
#print axioms ArithmeticJets.FiniteRigidityBootstrap.strip_X_sub_one_pow
#print axioms ArithmeticJets.FiniteRigidityBootstrap.hasseDeriv_eval_one_eq_stripped
#print axioms ArithmeticJets.FiniteRigidityBootstrap.poly_eval_finset_sum
#print axioms ArithmeticJets.FiniteRigidityBootstrap.poly_eval_finset_prod
#print axioms ArithmeticJets.FiniteRigidityBootstrap.choose_le_two_pow
#print axioms ArithmeticJets.FiniteRigidityBootstrap.stripped_eval_one_abs_le
#print axioms ArithmeticJets.FiniteRigidityBootstrap.two_thirds_lt_log_two
#print axioms ArithmeticJets.FiniteRigidityBootstrap.log_twelve_lt_three
#print axioms ArithmeticJets.FiniteRigidityBootstrap.theta_ge_div_six
#print axioms ArithmeticJets.FiniteRigidityBootstrap.two_pow_div_six_lt_primorial
#print axioms ArithmeticJets.FiniteRigidityBootstrap.primorial_le_abs_mul_good_primes
#print axioms ArithmeticJets.FiniteRigidityBootstrap.fwdDiff_abs_le_two_pow_mul
#print axioms ArithmeticJets.FiniteRigidityBootstrap.propagate_mod_period_shiftEval
#print axioms ArithmeticJets.FiniteRigidityBootstrap.finite_interval_polynomial_rigidity
#print axioms ArithmeticJets.FiniteRigidityBootstrap.finite_window_full_period_rigidity
#print axioms ArithmeticJets.FiniteRigidityBootstrap.descFactorial_cast_rat
#print axioms ArithmeticJets.FiniteRigidityBootstrap.newtonRatPoly_eval
#print axioms ArithmeticJets.FiniteRigidityBootstrap.newtonPoly_lock_of_overlap
#print axioms ArithmeticJets.FiniteRigidityBootstrap.step_degree_le_prev_horizon
#print axioms ArithmeticJets.FiniteRigidityBootstrap.global_subexponential_polynomial_rigidity
#print axioms ArithmeticJets.FiniteRigidityBootstrap.global_period_p_polynomial_rigidity

-- ThreeMarksAbcEquivalence
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarkExp_sum
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.veronese_hyperplane_eval_eq
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.veronesePoint_primitive
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.exp_multiset_eq
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarkExpX_multiset
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarkExpY_multiset
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarkExpZ_multiset
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.targetDecreasingList_pairwise
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.targetDecreasingList_coe
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.targetDecreasingList_getD
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.evalThreeMarkForm_factorization
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.sortedValuations_eq_target
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.localFlagCost_eq
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.primeFactors_prod_evalThreeMarkForm
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.flagCount_eq_choose_mul_log_radical
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.sup_veronesePoint_eq_max_pow
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.veroneseHeight_eq_choose_mul_log_max
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.log_max_add_sandwich
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.choose_two_r_add_two_pos
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarks_flag_ineq_at_const_iff_max_abc
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarks_flag_ineq_iff_abc
#print axioms ArithmeticJets.ThreeMarksAbcEquivalence.threeMarks_all_arrangements_uniform

-- Theory Roadmap #2: Minkowski theta profiles, GL_n(Z) spectrum invariance, and Arakelov step
#print axioms ArithmeticJets.MinkowskiTheta.thetaProfile_sub_eq_filtered
#print axioms ArithmeticJets.MinkowskiTheta.thetaProfile_ne_zero_of_nonempty
#print axioms ArithmeticJets.MinkowskiTheta.theta_profile_unique
#print axioms ArithmeticJets.MinkowskiTheta.theta_eventually_ne_of_ne
#print axioms ArithmeticJets.MinkowskiTheta.theta_separation_witness
#print axioms ArithmeticJets.MinkowskiTheta.glVecEquiv_apply
#print axioms ArithmeticJets.MinkowskiTheta.mulVec_glIntToReal
#print axioms ArithmeticJets.MinkowskiTheta.sq_length_spectrum_gl_invariant
#print axioms ArithmeticJets.MinkowskiTheta.trunc_theta_gl_invariant
#print axioms ArithmeticJets.MinkowskiTheta.arakelov_theta_covolume_step
#print axioms ArithmeticJets.MinkowskiTheta.arakelov_cumul_covolume_step

-- Integer tests for global and eventual nonnegativity
#print axioms ArithmeticJets.OrderTwo.roots_test
#print axioms ArithmeticJets.OrderTwo.nonreal_test
#print axioms ArithmeticJets.OrderTwo.parity_all
#print axioms ArithmeticJets.OrderTwo.parity_late
#print axioms ArithmeticJets.OrderTwo.parity_roots
#print axioms ArithmeticJets.OrderTwo.int_neg_primrec
#print axioms ArithmeticJets.OrderTwo.int_sub_primrec
#print axioms ArithmeticJets.OrderTwo.int_le_primrec
#print axioms ArithmeticJets.OrderTwo.surd_primrec
#print axioms ArithmeticJets.OrderTwo.lane_primrec
#print axioms ArithmeticJets.OrderTwo.test_primrec
#print axioms ArithmeticJets.OrderTwo.algorithm_primrec
#print axioms ArithmeticJets.OrderTwo.surd_correct
#print axioms ArithmeticJets.OrderTwo.lane_correct
#print axioms ArithmeticJets.OrderTwo.positivityOrderTwo_of_test
#print axioms ArithmeticJets.OrderTwo.lane_test
#print axioms ArithmeticJets.OrderTwo.test_correct
#print axioms ArithmeticJets.OrderTwo.positivityOrderTwo

-- EffectiveFaltingsAndCosets & VojtaAndSectorBridges (Issue #181)
#print axioms EffectiveFaltingsCosets.iterate_mul_eq_pow
#print axioms EffectiveFaltingsCosets.primrec₂_nat_pow
#print axioms EffectiveFaltingsCosets.primrec_pow_const
#print axioms EffectiveFaltingsCosets.primrec_const_pow
#print axioms EffectiveFaltingsCosets.nat_rec_sum_range
#print axioms EffectiveFaltingsCosets.primrec_sum_range_succ
#print axioms EffectiveFaltingsCosets.primrec_jump
#print axioms EffectiveFaltingsCosets.primrec_constantSizeC
#print axioms EffectiveFaltingsCosets.primrec_comparisonConstantDiagonal
#print axioms EffectiveFaltingsCosets.primrec_auxiliaryConstant
#print axioms EffectiveFaltingsCosets.primrec_constantZero
#print axioms EffectiveFaltingsCosets.primrec_blockSize
#print axioms EffectiveFaltingsCosets.primrec_baseBound_zero
#print axioms EffectiveFaltingsCosets.primrec_jump_iter
#print axioms EffectiveFaltingsCosets.primrec_vojtaConst
#print axioms EffectiveFaltingsCosets.primrec_jump_iter_vojtaConst
#print axioms EffectiveFaltingsCosets.computable_jump_iter_vojtaConst
#print axioms EffectiveFaltingsCosets.two_pow_le_ack_three
#print axioms EffectiveFaltingsCosets.le_ack_three_self
#print axioms EffectiveFaltingsCosets.ack_iter_mono
#print axioms EffectiveFaltingsCosets.self_le_ack_iter
#print axioms EffectiveFaltingsCosets.mul_le_ack_three
#print axioms EffectiveFaltingsCosets.pow_le_ack_three_two
#print axioms EffectiveFaltingsCosets.two_mul_add_three_le_two_pow
#print axioms EffectiveFaltingsCosets.add_self_le_ack_three
#print axioms EffectiveFaltingsCosets.DomBy.mono
#print axioms EffectiveFaltingsCosets.DomBy.const
#print axioms EffectiveFaltingsCosets.DomBy.id
#print axioms EffectiveFaltingsCosets.DomBy.add
#print axioms EffectiveFaltingsCosets.DomBy.mul
#print axioms EffectiveFaltingsCosets.DomBy.pow
#print axioms EffectiveFaltingsCosets.DomBy.comp
#print axioms EffectiveFaltingsCosets.DomBy.sum_range
#print axioms EffectiveFaltingsCosets.domBy_baseBound_zero
#print axioms EffectiveFaltingsCosets.ack_iterate_le
#print axioms EffectiveFaltingsCosets.ack_iterate_le_self_add
#print axioms EffectiveFaltingsCosets.strictMono_add_le
#print axioms EffectiveFaltingsCosets.ack_four_zero
#print axioms EffectiveFaltingsCosets.ack_four_one
#print axioms EffectiveFaltingsCosets.ack_five_zero
#print axioms EffectiveFaltingsCosets.ack_four_two_ge
#print axioms EffectiveFaltingsCosets.baseBound_le_ack_four_iter4
#print axioms EffectiveFaltingsCosets.monotone_iterate
#print axioms EffectiveFaltingsCosets.iterate_le_of_le_iterate
#print axioms EffectiveFaltingsCosets.five_mul_add_three_le_two_pow
#print axioms EffectiveFaltingsCosets.five_mul_le_ack_three
#print axioms EffectiveFaltingsCosets.jump_le_ack_succ_iter4
#print axioms EffectiveFaltingsCosets.jump_iter_baseBound_le
#print axioms EffectiveFaltingsCosets.jump_iter_vojtaConst_le_ack
#print axioms EffectiveFaltingsCosets.coeffHeight_nonneg
#print axioms EffectiveFaltingsCosets.one_add_log_abs_discr_nonneg
#print axioms EffectiveFaltingsCosets.boundaryCount_nonneg
#print axioms EffectiveFaltingsCosets.Bounded.mono
#print axioms EffectiveFaltingsCosets.Exceptional.mono
#print axioms EffectiveFaltingsCosets.AlgOfSize.mono
#print axioms EffectiveFaltingsCosets.SizedSubgroup.mono
#print axioms EffectiveFaltingsCosets.OffCosetsWith.mono
#print axioms EffectiveFaltingsCosets.CosetListWith.mono
#print axioms EffectiveFaltingsCosets.explicitWith_imp_ackermannBounds
#print axioms EffectiveFaltingsCosets.offCosetsWith_of_offCutCosetsWith
#print axioms EffectiveFaltingsCosets.cutOutInWeight_imp_ackermannOffCosets
#print axioms EffectiveFaltingsCosets.effectiveFaltingsCosets_statement_iff
#print axioms EffectiveFaltingsCosets.explicitWith_vojtaConst_iff
#print axioms EffectiveFaltingsBridge.coordinates_toCosets_iff
#print axioms EffectiveFaltingsBridge.isLawOn_toCosets_iff
#print axioms EffectiveFaltingsBridge.offCosetsWith_of_cosets
#print axioms EffectiveFaltingsBridge.additionLawsExist_of_cosets
#print axioms EffectiveFaltingsBridge.effectiveFaltings_of_explicitWith
#print axioms EffectiveFaltingsBridge.effectiveFaltings_of_statement
#print axioms EffectiveFaltingsBridge.effectiveFaltings_of_ackermann_and_laws
#print axioms VojtaConjecture.Arithmetic.TowerBounds.Bounded.mono
#print axioms VojtaConjecture.Arithmetic.TowerBounds.Data.exceptional_mono
#print axioms VojtaConjecture.Arithmetic.TowerBounds.Data.supports_subset_exceptional
#print axioms VojtaConjecture.Arithmetic.TowerBounds.Data.exceptionalCloseds_ne_top
#print axioms VojtaConjecture.Arithmetic.TowerBounds.Inequality.mono_err
#print axioms VojtaConjecture.Arithmetic.TowerBounds.vojtaBothDegrees_of_vojtaExplicitWith
#print axioms VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit_imp_vojtaBothDegrees
#print axioms VojtaConjecture.vojtaConjecture_statement_iff
#print axioms PolynomialValues.mem_sector_zero_arctan_iff
#print axioms PolynomialValues.int_pair_mem_sector_zero_arctan_iff
#print axioms PolynomialValues.bijOn_int_sector_of_nat_cone
#print axioms PolynomialValues.degreeTwo_imp_sectorPacking_totalDegree
#print axioms PolynomialValues.sectors_iff_degreeTwo_and_not_irrational

-- SkolemWave
#print axioms ArithmeticJets.Skolem.wave_difference
#print axioms ArithmeticJets.Skolem.wave_order
#print axioms ArithmeticJets.Skolem.exists_wave

-- SkolemSample
#print axioms ArithmeticJets.Skolem.solutions_finite
#print axioms ArithmeticJets.Skolem.shift_solution
#print axioms ArithmeticJets.Skolem.shift_solution_injective
#print axioms ArithmeticJets.Skolem.sample_space

-- SkolemDimension
#print axioms ArithmeticJets.Skolem.separate
#print axioms ArithmeticJets.Skolem.wave_cost
#print axioms ArithmeticJets.Skolem.total_cost
#print axioms ArithmeticJets.Skolem.decompose

-- SkolemClasses
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.first_coeff
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.classFormExists_of_linear
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.classFormCount_of_linear
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.classFormExists
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.classFormCount

-- SkolemRank
#print axioms ArithmeticJets.Skolem.span_upper
#print axioms ArithmeticJets.Skolem.mem_shiftSpan
#print axioms ArithmeticJets.Skolem.shiftSpan_stable
#print axioms ArithmeticJets.Skolem.shiftSpan_le
#print axioms ArithmeticJets.Skolem.shiftSpan_rank
#print axioms ArithmeticJets.Skolem.zero_of_initial_window

-- SkolemHankel
#print axioms ArithmeticJets.Skolem.shift_apply
#print axioms ArithmeticJets.Skolem.extend_product
#print axioms ArithmeticJets.Skolem.hankel_bound
#print axioms ArithmeticJets.Skolem.hankel_nonsingular
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.classFormHankel

-- SkolemSimple
#print axioms ArithmeticJets.Skolem.annihilate
#print axioms ArithmeticJets.Skolem.simple_solutions
#print axioms ArithmeticJets.Skolem.simple_space
#print axioms ArithmeticJets.Skolem.pure_stable
#print axioms ArithmeticJets.Skolem.pure_eigen
#print axioms ArithmeticJets.Skolem.pure_degree

-- SkolemTame
#print axioms SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence_get
#print axioms SkolemPositivity.Arithmetic.Roth.Subspace.listRecurrence_next
#print axioms SkolemPositivity.Arithmetic.Roth.Subspace.zip_dot
#print axioms SkolemPositivity.Arithmetic.Roth.Subspace.list_linear
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.dominantCount_le_order
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.tameClasses_of_orderFive
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.positivityOrderFive_of_tame

-- SkolemPositivity
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.count_le_of_dets
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.tame_of_dets
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.sign_of_dets
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.degree_zero_of_simple
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.simpleListDominant_proof
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.stable_or_oscillating_of_degree_zero
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.stableOrOscillating_of_tame
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.simpleDominant_of_stable
#print axioms SkolemPositivity.Arithmetic.Roth.Positivity.simple_of_simpleDominant
#print axioms SkolemPositivity.statement_iff

-- RankTwoIntegral
#print axioms ArithmeticJets.RankTwo.integral_of_geometric
#print axioms ArithmeticJets.RankTwo.integer_of_multiple
#print axioms ArithmeticJets.RankTwo.integer_coefficients
#print axioms ArithmeticJets.RankTwo.repeated_integer
#print axioms ArithmeticJets.RankTwo.repeated_nonzero
#print axioms ArithmeticJets.RankTwo.term_bound

-- RankTwoDominance
#print axioms ArithmeticJets.RankTwo.real_of_gap
#print axioms ArithmeticJets.RankTwo.modulus_gap
#print axioms ArithmeticJets.RankTwo.ratio_growth
#print axioms ArithmeticJets.RankTwo.ratio_bound
#print axioms ArithmeticJets.RankTwo.sign_of_larger
#print axioms ArithmeticJets.RankTwo.det_lower
#print axioms ArithmeticJets.RankTwo.amplitude_bound
#print axioms ArithmeticJets.RankTwo.leading_sign

-- RankTwoCircle
#print axioms ArithmeticJets.RankTwo.trace_fraction
#print axioms ArithmeticJets.RankTwo.traceNumerator_eq
#print axioms ArithmeticJets.RankTwo.traceNumerator_coprime
#print axioms ArithmeticJets.RankTwo.trace_denominator
#print axioms ArithmeticJets.RankTwo.circle_trace
#print axioms ArithmeticJets.RankTwo.circle_zero
#print axioms ArithmeticJets.RankTwo.den_too_large

-- RankTwoSign
#print axioms ArithmeticJets.RankTwo.integral_pair
#print axioms ArithmeticJets.RankTwo.circle_nonzero
#print axioms ArithmeticJets.RankTwo.affine_nonzero
#print axioms ArithmeticJets.RankTwo.distinct_sign

-- RankTwoPeriod
#print axioms ArithmeticJets.RankTwo.le_twice_totient_sq
#print axioms ArithmeticJets.RankTwo.root_ratio_degree
#print axioms ArithmeticJets.RankTwo.ratio_not_torsion

-- RankTwoSample
#print axioms ArithmeticJets.RankTwo.inherited_root
#print axioms ArithmeticJets.RankTwo.recurrence_monic_degree
#print axioms ArithmeticJets.RankTwo.isolate_sample
#print axioms ArithmeticJets.RankTwo.sampled_nontorsion

-- RankTwoUniform
#print axioms ArithmeticJets.RankTwo.dominantPart_two
#print axioms ArithmeticJets.RankTwo.dominantPart_one
#print axioms ArithmeticJets.RankTwo.threshold_computable
#print axioms ArithmeticJets.RankTwo.height_pos
#print axioms ArithmeticJets.RankTwo.samples_le_height

-- Unconditional `BombieriLangHypersurface.SizedDataExist` & Cross-Archive Deductions
#print axioms ArithmeticJets.BombieriLangSizedData.bounded_mono
#print axioms ArithmeticJets.BombieriLangSizedData.bounded_of_polySizeThreshold_le
#print axioms ArithmeticJets.BombieriLangSizedData.exceptional_mono
#print axioms ArithmeticJets.BombieriLangSizedData.algOfSize_mono
#print axioms ArithmeticJets.BombieriLangSizedData.quotOfSize_mono
#print axioms ArithmeticJets.BombieriLangSizedData.coord_ne_zero_of_not_mem
#print axioms ArithmeticJets.BombieriLangSizedData.adjoin_indeterminateValues_some_eq_top
#print axioms ArithmeticJets.BombieriLangSizedData.isAlgebraic_of_isFractionRing
#print axioms ArithmeticJets.BombieriLangSizedData.isAlgebraic_over_adjoin_indeterminateValues
#print axioms ArithmeticJets.BombieriLangSizedData.exists_coord_transcendenceBasis
#print axioms ArithmeticJets.BombieriLangSizedData.isScalarTower_rat
#print axioms ArithmeticJets.BombieriLangSizedData.algebraicIndependent_rat_iff_base
#print axioms ArithmeticJets.BombieriLangSizedData.isAlgebraic_over_rat_adjoin_of_transcendenceBasis
#print axioms ArithmeticJets.BombieriLangSizedData.clear_denominators_mvPolynomial_family
#print axioms ArithmeticJets.BombieriLangSizedData.optionEquivLeft_rename_some
#print axioms ArithmeticJets.BombieriLangSizedData.exists_algOfSize_of_isAlgebraic
#print axioms ArithmeticJets.BombieriLangSizedData.exists_quotOfSize_of_primitive_and_relevant
#print axioms ArithmeticJets.BombieriLangSizedData.kaehlerBasisOfTranscendenceBasis_apply
#print axioms ArithmeticJets.BombieriLangSizedData.wedgeD_span_eq_top
#print axioms ArithmeticJets.BombieriLangSizedData.pluriForm_eq_smul_tprod_wedgeD
#print axioms ArithmeticJets.BombieriLangSizedData.sizedDataExist
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLangHypersurface_statement_iff
#print axioms ArithmeticJets.BombieriLangSizedData.isGeneralType_toHypersurfaceVariety_iff
#print axioms ArithmeticJets.BombieriLangSizedData.pointsNotDense_of_int_hypersurface
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLang_of_oneHypersurface
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLang_of_withForms
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLang_of_oneHypersurfaceOver
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLang_of_fromEquations
#print axioms ArithmeticJets.BombieriLangSizedData.isTranscendenceBasis_of_algOfSize_coords
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLangWith_of_generalOver
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLangWith_mono
#print axioms ArithmeticJets.BombieriLangSizedData.fromEquations_imp_bombieriLang_and_with
#print axioms ArithmeticJets.BombieriLangSizedData.bombieriLangBound_of_withForms_and_generalOver

-- SkolemRankTwo
#print axioms ArithmeticJets.RankTwo.one_wave
#print axioms ArithmeticJets.RankTwo.periodic_pair
#print axioms ArithmeticJets.RankTwo.sign_or_period
#print axioms ArithmeticJets.RankTwo.finite_zero_test
#print axioms ArithmeticJets.RankTwo.sign_of_count
#print axioms ArithmeticJets.RankTwo.sign_of_rank_two
#print axioms ArithmeticJets.RankTwo.signThreshold_order_two

-- RankTwoTest
#print axioms ArithmeticJets.RankTwo.zeroBefore_iff
#print axioms ArithmeticJets.RankTwo.hasZero_iff
#print axioms ArithmeticJets.RankTwo.hasZero_correct

-- Deficit series and quantitative Möbius rigidity for the signed quadratic kernels
#print axioms ArithmeticJets.Kernel.theta_errors
#print axioms ArithmeticJets.Kernel.theta_block
#print axioms ArithmeticJets.Kernel.count_block
#print axioms ArithmeticJets.Kernel.primeWeight_scale
#print axioms ArithmeticJets.Kernel.reciprocal_cubes
#print axioms ArithmeticJets.Kernel.sum_divisor_bound
#print axioms ArithmeticJets.Kernel.inversion_bound
#print axioms ArithmeticJets.Kernel.gap_at_one
#print axioms ArithmeticJets.Kernel.deficit_series
#print axioms ArithmeticJets.Kernel.prime_budget
#print axioms ArithmeticJets.Kernel.prime_deficit
#print axioms ArithmeticJets.Kernel.block_budget
#print axioms ArithmeticJets.Kernel.prime_tail_deficit
#print axioms ArithmeticJets.Kernel.mass_ramp
#print axioms ArithmeticJets.Kernel.rampSum_pad
#print axioms ArithmeticJets.Kernel.mass_rampSum
#print axioms ArithmeticJets.Kernel.sum_ramp_formula
#print axioms ArithmeticJets.Kernel.mass_rampSum_mul
#print axioms ArithmeticJets.Kernel.mass_ramp_limit
#print axioms ArithmeticJets.Kernel.mass_rampSum_limit
#print axioms ArithmeticJets.Kernel.mass_gap_limit
#print axioms ArithmeticJets.Kernel.knotWeight_eq
#print axioms ArithmeticJets.Kernel.sum_knots_le_mass
#print axioms ArithmeticJets.Kernel.mass_gap
#print axioms ArithmeticJets.Kernel.mass_add_endpoint
#print axioms ArithmeticJets.Kernel.hasSum_knots
#print axioms ArithmeticJets.Kernel.divisor_variation
#print axioms ArithmeticJets.Kernel.moebius_rigidity
#print axioms ArithmeticJets.Kernel.missing_squarefree
#print axioms ArithmeticJets.Kernel.cardinal_deficit
#print axioms ArithmeticJets.Kernel.cardinal_height
#print axioms ArithmeticJets.Kernel.slope_rampSum
#print axioms ArithmeticJets.Kernel.slope_gap
#print axioms ArithmeticJets.Kernel.sum_floor_jump
#print axioms ArithmeticJets.Kernel.slope_gap_jump
#print axioms ArithmeticJets.Kernel.slope_gap_one
#print axioms ArithmeticJets.Kernel.slope_gap_prime
#print axioms ArithmeticJets.Kernel.gap_two
#print axioms ArithmeticJets.Kernel.sum_primeWeight_le
#print axioms ArithmeticJets.Kernel.prime_charge
#print axioms ArithmeticJets.Kernel.charge_two
#print axioms ArithmeticJets.Kernel.coeff_one_le
#print axioms ArithmeticJets.Kernel.positive_charge
#print axioms ArithmeticJets.Kernel.odd_square_budget
#print axioms ArithmeticJets.Kernel.squarefree_count
#print axioms ArithmeticJets.Kernel.knotMass_nonneg
#print axioms ArithmeticJets.Kernel.gap_of_knotMass
#print axioms ArithmeticJets.Kernel.variation_eq
#print axioms ArithmeticJets.Kernel.local_variation

-- Signed quadratic kernels for the weighted LCM
#print axioms ArithmeticJets.Smoothed.shape_deriv
#print axioms ArithmeticJets.Smoothed.slope_antitone
#print axioms ArithmeticJets.Smoothed.shape_nonneg
#print axioms ArithmeticJets.Smoothed.shape_one
#print axioms ArithmeticJets.Smoothed.shape_self
#print axioms ArithmeticJets.Smoothed.shape_floor
#print axioms ArithmeticJets.Smoothed.log_div_half
#print axioms ArithmeticJets.Smoothed.integral_sq_log
#print axioms ArithmeticJets.Smoothed.integral_shape
#print axioms ArithmeticJets.Smoothed.shape_sum_error
#print axioms ArithmeticJets.Smoothed.weighted_log_uniform
#print axioms ArithmeticJets.Smoothed.ramp_sum
#print axioms ArithmeticJets.Smoothed.ramp_error
#print axioms ArithmeticJets.Smoothed.ramp_tail
#print axioms ArithmeticJets.Smoothed.rampSix_eq
#print axioms ArithmeticJets.Smoothed.checkRamps_sound
#print axioms ArithmeticJets.Smoothed.sum_from_one
#print axioms ArithmeticJets.Smoothed.log_factorization
#print axioms ArithmeticJets.Smoothed.log_margin
#print axioms ArithmeticJets.Smoothed.prefix_verified
#print axioms ArithmeticJets.Smoothed.weight_moments
#print axioms ArithmeticJets.Smoothed.step_overshoot
#print axioms ArithmeticJets.Smoothed.kernel_endpoint
#print axioms ArithmeticJets.Smoothed.kernel_dilated
#print axioms ArithmeticJets.Smoothed.weighted_log_lcm_cubic
#print axioms ArithmeticJets.Smoothed.smoothed_lcm_lower
#print axioms ArithmeticJets.Smoothed.sqrt_margin
#print axioms ArithmeticJets.Smoothed.smoothed_lcm_target
#print axioms ArithmeticJets.Smoothed.ramp_endpoint
#print axioms ArithmeticJets.Smoothed.ramp_affine
#print axioms ArithmeticJets.Smoothed.ramp_between
#print axioms ArithmeticJets.Smoothed.ramp_cell
#print axioms ArithmeticJets.Smoothed.ramp_scale
#print axioms ArithmeticJets.Smoothed.sum_log_by_multiples
#print axioms ArithmeticJets.Smoothed.weighted_log_lcm_lower
#print axioms ArithmeticJets.Smoothed.trapezoid_cell
#print axioms ArithmeticJets.Smoothed.trapezoid_sum

-- Simultaneous jet minima, Zeta-free binomial-LCM bounds, and prime-power jump verification
#print axioms ArithmeticJets.SimultaneousMinima.evenBlock_card
#print axioms ArithmeticJets.SimultaneousMinima.nat_sqrt_eq_on_evenBlock
#print axioms ArithmeticJets.SimultaneousMinima.joint_newton_covolume_prod
#print axioms ArithmeticJets.SimultaneousMinima.joint_newton_covolume_eq_weighted_lcm
#print axioms ArithmeticJets.SimultaneousMinima.shortGridWitness_prefix_zero
#print axioms ArithmeticJets.SimultaneousMinima.shortGridWitness_at_k_pos
#print axioms ArithmeticJets.SimultaneousMinima.sum_range_choose_hockey_stick
#print axioms ArithmeticJets.SimultaneousMinima.shortGridWitness_vandermonde_sum
#print axioms ArithmeticJets.SimultaneousMinima.shortGridWitness_le_choose
#print axioms ArithmeticJets.SimultaneousMinima.mul_choose_add_dvd
#print axioms ArithmeticJets.SimultaneousMinima.mul_choose_dvd_lcmUpTo
#print axioms ArithmeticJets.SimultaneousMinima.sum_Icc_mul_choose
#print axioms ArithmeticJets.SimultaneousMinima.two_pow_pred_le_lcmUpTo
#print axioms ArithmeticJets.SimultaneousMinima.two_pow_le_mid_mul_choose_odd
#print axioms ArithmeticJets.SimultaneousMinima.two_pow_le_lcmUpTo_of_ge_seven
#print axioms ArithmeticJets.SimultaneousMinima.zeta_free_covolume_two_pow_le
#print axioms ArithmeticJets.SimultaneousMinima.zeta_free_weighted_lcm_cubic_lower_exact
#print axioms ArithmeticJets.SimultaneousMinima.log_two_lt_eighteen_twentyFifths
#print axioms ArithmeticJets.SimultaneousMinima.sum_Ico_eq_sum_range_weighted_lcm
#print axioms ArithmeticJets.SimultaneousMinima.zeta_free_weighted_lcm_cubic_lower_ge_six
#print axioms ArithmeticJets.SimultaneousMinima.zeta_free_weighted_lcm_cubic_lower
#print axioms ArithmeticJets.SimultaneousMinima.log_lcmUpTo_succ_sub
#print axioms ArithmeticJets.SimultaneousMinima.lcmUpTo_succ_of_not_isPrimePow
#print axioms ArithmeticJets.SimultaneousMinima.lcmUpTo_prime_pow
#print axioms ArithmeticJets.SimultaneousMinima.three_fifths_lt_log_two_aux
#print axioms ArithmeticJets.SimultaneousMinima.two_pow_lbExp_le_lcmUpTo
#print axioms ArithmeticJets.SimultaneousMinima.lbCoeffSum_mul_le_weighted_lcm
#print axioms ArithmeticJets.SimultaneousMinima.lt_mul_sqrt_of_sq_lt
#print axioms ArithmeticJets.SimultaneousMinima.lcm_rh_target_one_to_twentyFive

-- Split marked divisors on the Laurent-series ring
#print axioms SharpMordellConjecture.evaluation_surjective
#print axioms SharpMordellConjecture.split_quotient
#print axioms SharpMordellConjecture.mark_ideal_ne_bot
#print axioms SharpMordellConjecture.character_exhaustion
#print axioms SharpMordellConjecture.marked_of_divisor
#print axioms SharpMordellConjecture.split_quotient_properties
#print axioms SharpMordellConjecture.finite_unramified_of_integral_marks
#print axioms SharpMordellConjecture.divisor_reduction_of_marked
#print axioms SharpMordellConjecture.mark_ideal_properties
#print axioms SharpMordellConjecture.marked_height_of_divisor
#print axioms SharpMordellConjecture.pair_height_iff_divisor
#print axioms SharpMordellConjecture.rings_iff_point_and_divisor

-- Sharp Mordell specification and reductions
#print axioms SharpMordellConjecture.computable_iterated_bound
#print axioms SharpMordellConjecture.nested_computable
#print axioms SharpMordellConjecture.ack_le_nested
#print axioms SharpMordellConjecture.conductor_mul_degree_le
#print axioms SharpMordellConjecture.pointed_of_disc
#print axioms SharpMordellConjecture.disc_sandwich
#print axioms SharpMordellConjecture.least_of_comparisons
#print axioms SharpMordellConjecture.disc_is_psi
#print axioms SharpMordellConjecture.comparable_of_disc
#print axioms SharpMordellConjecture.degree_of_height
#print axioms SharpMordellConjecture.disc_coeff_one
#print axioms SharpMordellConjecture.disc_coeff_mul
#print axioms SharpMordellConjecture.disc_span_mul
#print axioms SharpMordellConjecture.disc_window
#print axioms SharpMordellConjecture.disc_window_endpoint
#print axioms SharpMordellConjecture.bounded_disc_pole_zero
#print axioms SharpMordellConjecture.bounded_disc_pole_add
#print axioms SharpMordellConjecture.isDisc_zero_iff
#print axioms SharpMordellConjecture.isDisc_iff_short
#print axioms SharpMordellConjecture.isDisc_iff_all
#print axioms SharpMordellConjecture.finite_place_disc_iff
#print axioms SharpMordellConjecture.bounded_difference
#print axioms SharpMordellConjecture.psi_exists
#print axioms SharpMordellConjecture.psi_of_one
#print axioms SharpMordellConjecture.conductor_nonneg
#print axioms SharpMordellConjecture.sharp_disc
#print axioms SharpMordellConjecture.explicit_of_disc
#print axioms SharpMordellConjecture.all_with_of_disc
#print axioms SharpMordellConjecture.all_of_all_with
#print axioms SharpMordellConjecture.divisor_forms_mono
#print axioms SharpMordellConjecture.divisor_forms_of_ack
#print axioms SharpMordellConjecture.sharp_disc_mono
#print axioms SharpMordellConjecture.statement_iff
#print axioms SharpMordellConjecture.etale_localization_integrally_closed
#print axioms SharpMordellConjecture.chart_localization_integrally_closed
#print axioms SharpMordellConjecture.stalk_integrally_closed
#print axioms SharpMordellConjecture.closed_residue_degree_pos
#print axioms SharpMordellConjecture.stalk_constants
#print axioms SharpMordellConjecture.local_relation
#print axioms SharpMordellConjecture.polynomial_degree_le
#print axioms SharpMordellConjecture.count_fibers
#print axioms SharpMordellConjecture.section_unique
#print axioms SharpMordellConjecture.centre_injective
#print axioms SharpMordellConjecture.residue_structure_map
#print axioms SharpMordellConjecture.split_points
#print axioms SharpMordellConjecture.geometric_fiber_card
#print axioms SharpMordellConjecture.split_degree
#print axioms SharpMordellConjecture.splitting_iff_exists
#print axioms SharpMordellConjecture.common_field
#print axioms SharpMordellConjecture.embeddings_descend
#print axioms SharpMordellConjecture.lift_section
#print axioms SharpMordellConjecture.change_curve
#print axioms SharpMordellConjecture.rational_over_mark
#print axioms SharpMordellConjecture.split_of_rational_support
#print axioms SharpMordellConjecture.splitting_exists
#print axioms SharpMordellConjecture.splitting_properties
#print axioms SharpMordellConjecture.geometry_iff_remaining
#print axioms SharpMordellConjecture.statement_iff_without_splitting
#print axioms SharpMordellConjecture.divisor_height_mono
#print axioms SharpMordellConjecture.bound_bad
#print axioms SharpMordellConjecture.root_count
#print axioms SharpMordellConjecture.disc_of_degree
#print axioms SharpMordellConjecture.regular_of_monic
#print axioms SharpMordellConjecture.marked_degree
#print axioms SharpMordellConjecture.vanishes_of_pow
#print axioms SharpMordellConjecture.marked_squarefree
#print axioms SharpMordellConjecture.marked_roots_injective
#print axioms SharpMordellConjecture.marked_ideal_radical
#print axioms SharpMordellConjecture.disc_of_heights
#print axioms SharpMordellConjecture.statement_iff_without_disc

-- Rational support and canonical heights under base change
#print axioms SharpMordellConjecture.card_le_degree
#print axioms SharpMordellConjecture.card_eq_degree_iff
#print axioms SharpMordellConjecture.section_of_degree_one
#print axioms SharpMordellConjecture.section_fiber
#print axioms SharpMordellConjecture.enumerate_fibers
#print axioms SharpMordellConjecture.split_rational_support
#print axioms SharpMordellConjecture.canonical_of_divisor_forms
#print axioms SharpMordellConjecture.canonical_of_divisor
#print axioms SharpMordellConjecture.statement_iff_four_estimates
#print axioms SharpMordellConjecture.disc_of_divisor_disc
#print axioms SharpMordellConjecture.divisor_disc_of_empty
#print axioms SharpMordellConjecture.height_of_divisor
#print axioms SharpMordellConjecture.divisor_height_top_iff
#print axioms SharpMordellConjecture.polar_of_pluriform
#print axioms SharpMordellConjecture.polar_empty_iff
#print axioms SharpMordellConjecture.polar_forms_empty_iff
#print axioms SharpMordellConjecture.section_reduction
#print axioms SharpMordellConjecture.curve_good_of_pair
#print axioms SharpMordellConjecture.empty_good_iff
#print axioms SharpMordellConjecture.pole_zero_iff
#print axioms SharpMordellConjecture.ideal_of_degree_zero
#print axioms SharpMordellConjecture.pair_zero_iff
#print axioms SharpMordellConjecture.height_bounds_iff_paired
#print axioms SharpMordellConjecture.statement_iff_paired

-- Inertia and rank loss at discriminant primes
#print axioms ClassGroupsAndFields.CountingFields.pow_corank_dvd_det
#print axioms ClassGroupsAndFields.CountingFields.exists_inertia_of_dvd_discr
#print axioms ClassGroupsAndFields.CountingFields.lift_moves_embedding
#print axioms ClassGroupsAndFields.CountingFields.exists_inertia_on_embeddings
#print axioms ClassGroupsAndFields.CountingFields.perm_index_pos
#print axioms ClassGroupsAndFields.CountingFields.card_image_add_perm_index_le
#print axioms ArithmeticJets.TraceRank.rank_le_map
#print axioms ArithmeticJets.TraceRank.gram_rank_le
#print axioms ArithmeticJets.TraceRank.integral_trace_eq
#print axioms ArithmeticJets.TraceRank.trace_gram
#print axioms ArithmeticJets.TraceRank.trace_rank_le
#print axioms ArithmeticJets.TraceRank.trace_rank_le_mod_prime
#print axioms ClassGroupsAndFields.CountingFields.exists_index_le_discr

-- From fixed discriminants to prescribed ramification
#print axioms ClassGroupsAndFields.CountingFields.exists_discriminant_patterns
#print axioms ClassGroupsAndFields.CountingFields.prime_support_bound
#print axioms ClassGroupsAndFields.CountingFields.discr_rpow_le
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.tower_square_step
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.transfer_cost
#print axioms ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.unramified_of_multiplicity

-- Cyclicity of tame inertia
#print axioms ClassGroupsAndFields.CountingFields.exists_inertia_character
#print axioms ClassGroupsAndFields.CountingFields.exists_fixed_uniformizer
#print axioms ClassGroupsAndFields.CountingFields.card_eq_one_of_fixed_uniformizer
#print axioms ClassGroupsAndFields.CountingFields.isCyclic_inertia_of_not_dvd

-- Discriminant upper bounds and finiteness with prescribed ramification
#print axioms ClassGroupsAndFields.CountingFields.cancel_small_factor
#print axioms ArithmeticJets.Newton.dvd_mul_esymm
#print axioms ArithmeticJets.Newton.dvd_pow_of_dvd_esymm
#print axioms ArithmeticJets.Newton.dvd_pow_of_power_sums
#print axioms ArithmeticJets.TraceRank.dvd_of_embedding_pow
#print axioms ArithmeticJets.TraceRank.trace_matrix_dvd_of_power_sums
#print axioms ClassGroupsAndFields.CountingFields.det_factorization_le_of_mulVec
#print axioms ClassGroupsAndFields.CountingFields.valuation_discr_le
#print axioms ClassGroupsAndFields.CountingFields.discr_dvd_of_support
#print axioms ClassGroupsAndFields.CountingFields.finite_of_ramification_support
#print axioms ClassGroupsAndFields.unramified_iff_card
#print axioms ClassGroupsAndFields.unramified_iff_squarefree_card

-- Combined field-counting equivalence
#print axioms ClassGroupsAndFields.local_index_bound
#print axioms ClassGroupsAndFields.statement_iff_two_bounds

-- Divisoriality of Logarithmic Pluricanonical Forms (`LogFormsDivisorial.lean`)
#print axioms ArithmeticJets.LogFormsDivisorial.chart_le_valuationSubring
#print axioms ArithmeticJets.LogFormsDivisorial.regularAt_mem_of_center
#print axioms ArithmeticJets.LogFormsDivisorial.unitOff_valuation_eq_one_of_offBoundary
#print axioms ArithmeticJets.LogFormsDivisorial.kaehlerBasisOfTranscendenceBasis_apply
#print axioms ArithmeticJets.LogFormsDivisorial.card_eq_n_of_isTranscendenceBasis
#print axioms ArithmeticJets.LogFormsDivisorial.pair_finTrdeg_and_trdeg_eq_n
#print axioms ArithmeticJets.LogFormsDivisorial.valuationSubring_eq_top_of_isAlgebraic
#print axioms ArithmeticJets.LogFormsDivisorial.not_isDivisorial_of_n_eq_zero
#print axioms ArithmeticJets.LogFormsDivisorial.residualField_mem_and_valuation
#print axioms ArithmeticJets.LogFormsDivisorial.coord_mem_residualField_and_val
#print axioms ArithmeticJets.LogFormsDivisorial.aeval_residualField_injective
#print axioms ArithmeticJets.LogFormsDivisorial.algebraicIndependent_cons_of_val_lt_one
#print axioms ArithmeticJets.LogFormsDivisorial.transcendenceBasis_and_finiteDimensional_over_adjoin
#print axioms ArithmeticJets.LogFormsDivisorial.dvr_bijective_of_dedekind_subring
#print axioms ArithmeticJets.LogFormsDivisorial.dvr_and_essFiniteType_of_val_lt_one
#print axioms ArithmeticJets.LogFormsDivisorial.isDiscreteValuationRing_of_isDivisorial
#print axioms ArithmeticJets.LogFormsDivisorial.derivation_mem_of_uniformizer_and_residual
#print axioms ArithmeticJets.LogFormsDivisorial.derivation_mul_zpow_div
#print axioms ArithmeticJets.LogFormsDivisorial.logJacobian_eq_det_mul_changeOfBasis
#print axioms ArithmeticJets.LogFormsDivisorial.logFormsAreDivisorial

-- Cross-archive `abc` hierarchy & Ridout-to-Roth Diophantine bridges (`AbcAndRidoutBridges.lean`)
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpInequalityAt_mono
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpFixed_of_relative
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpAll_of_sharpFixed
#print axioms ArithmeticJets.AbcAndRidoutBridges.abcFields_statement_iff
#print axioms ArithmeticJets.AbcAndRidoutBridges.inequalityFixed_of_slopeOne
#print axioms ArithmeticJets.AbcAndRidoutBridges.abcFields_of_abcRelative
#print axioms ArithmeticJets.AbcAndRidoutBridges.absoluteLogHeight_ratEquiv
#print axioms ArithmeticJets.AbcAndRidoutBridges.rat_div_num_den_of_isCoprime
#print axioms ArithmeticJets.AbcAndRidoutBridges.heightOneOfFinrankOne_absNorm_and_val
#print axioms ArithmeticJets.AbcAndRidoutBridges.logarithmicRadical_ratEquiv
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpInequalityAt_one_iff
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpAt_one_of_abcRationals
#print axioms ArithmeticJets.AbcAndRidoutBridges.sharpInequalityAt_one_iff_fits
#print axioms ArithmeticJets.AbcAndRidoutBridges.effectiveRoth_statement_iff
#print axioms ArithmeticJets.AbcAndRidoutBridges.abs_root_le_one_add_coefficientNorm
#print axioms ArithmeticJets.AbcAndRidoutBridges.liouville_algebraic_bound
#print axioms ArithmeticJets.AbcAndRidoutBridges.rothWith_of_ridoutWith_bound
#print axioms ArithmeticJets.AbcAndRidoutBridges.rothWith_of_ridoutWith
#print axioms ArithmeticJets.AbcAndRidoutBridges.rothWith_max_two_mul_of_ridoutWith
#print axioms ArithmeticJets.AbcAndRidoutBridges.primrec_ridoutExplicit
#print axioms ArithmeticJets.AbcAndRidoutBridges.computable_roth_of_effectiveRidout

-- Three-Mark Hyperplane General Position in Arbitrary Dimension (`ThreeMarksGeneralPosition.lean`)
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.det_single_one_col
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.det_mul_noninjective_zero
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.det_mul_rect
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.bidiag_minor_det
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeCoeff_succ_c
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeCoeff_eq_zero_of_gt
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeSubmatrix_eq_mul_divided
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.dividedSub_peel_left
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.dividedSub_peel_right
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeSubmatrix_det_nonneg
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeSubmatrix_det_pos
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.EdgeForm.ext
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.edgeFormMatrix_det_ne_zero
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.oddRadicalForm_injective
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.oddRadicalForm_mark_count
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.odd_radical_arrangement_det_ne_zero
#print axioms ArithmeticJets.ThreeMarksGeneralPosition.odd_radical_arrangement_rat_det_ne_zero

-- Height-Transfer Specialization & Fueter–Pólya Bridges (`HeightTransfer.lean`)
#print axioms ArithmeticJets.HeightTransfer.ratFunc_C_eq
#print axioms ArithmeticJets.HeightTransfer.ratFuncDerivFun_div
#print axioms ArithmeticJets.HeightTransfer.ratFuncDeriv_X
#print axioms ArithmeticJets.HeightTransfer.derivation_ratFunc_eq_smul
#print axioms ArithmeticJets.HeightTransfer.ratFuncDerivBasis_zero
#print axioms ArithmeticJets.HeightTransfer.isTranscendenceBasis_ratFunc_X
#print axioms ArithmeticJets.HeightTransfer.abcSite_size_iff
#print axioms ArithmeticJets.HeightTransfer.ringHom_aeval_int
#print axioms ArithmeticJets.HeightTransfer.aeval_int_irrel
#print axioms ArithmeticJets.HeightTransfer.abcSite_specialises
#print axioms ArithmeticJets.HeightTransfer.polyL1_zero
#print axioms ArithmeticJets.HeightTransfer.polyL1_add_le
#print axioms ArithmeticJets.HeightTransfer.polyL1_neg
#print axioms ArithmeticJets.HeightTransfer.polyL1_C_mul_le
#print axioms ArithmeticJets.HeightTransfer.polyL1_X_mul_le
#print axioms ArithmeticJets.HeightTransfer.polyL1_X_pow_one_sub_X_pow
#print axioms ArithmeticJets.HeightTransfer.abcSite_bounded_eval_zero_iff
#print axioms ArithmeticJets.HeightTransfer.quintic_nonneg_of_large
#print axioms ArithmeticJets.HeightTransfer.quartic_ne_zero_of_large
#print axioms ArithmeticJets.HeightTransfer.mvPoly_fin2_deg2_eq_quadForm
#print axioms ArithmeticJets.HeightTransfer.quadFormInt_pos_lead
#print axioms ArithmeticJets.HeightTransfer.quadFormInt_completed_diff
#print axioms ArithmeticJets.HeightTransfer.quadFormInt_cayley_collision
#print axioms ArithmeticJets.HeightTransfer.quadFormInt_cayley_disc_zero
#print axioms ArithmeticJets.HeightTransfer.quad_packing_contradiction
#print axioms ArithmeticJets.HeightTransfer.ico_block_eq
#print axioms ArithmeticJets.HeightTransfer.quadFormInt_lead_eq_one
#print axioms ArithmeticJets.HeightTransfer.fueter_polya_quadratic
#print axioms ArithmeticJets.HeightTransfer.sector_zero_pi_div_two_iff
#print axioms ArithmeticJets.HeightTransfer.degreeTwo_imp_pairingUnique
#print axioms ArithmeticJets.HeightTransfer.nat_pow_eq_three_mul_pow_zero
#print axioms ArithmeticJets.HeightTransfer.rat_pow_pm_three_eq_zero
#print axioms ArithmeticJets.HeightTransfer.fueter_fourTerm_offLines
#print axioms ArithmeticJets.HeightTransfer.fueter_collision_logHeight_ge_log_two
#print axioms ArithmeticJets.HeightTransfer.primeLogCount_fueter_coeffs_le
#print axioms ArithmeticJets.HeightTransfer.offLines_imp_injectiveFrom
#print axioms ArithmeticJets.HeightTransfer.offLines_imp_exists_injectiveFrom
#print axioms ArithmeticJets.HeightTransfer.offLines_imp_exists_ratInjective

-- Theory Roadmap #3: SNC Polydisk & Conditional Adelic Pluricanonical Capacity
#print axioms ArithmeticJets.PluricanonicalCapacity.unweightedPoleRadial_one
#print axioms ArithmeticJets.PluricanonicalCapacity.singleLogRadial_one
#print axioms ArithmeticJets.PluricanonicalCapacity.cgRadial_one
#print axioms ArithmeticJets.PluricanonicalCapacity.cgRadial_bounds
#print axioms ArithmeticJets.PluricanonicalCapacity.cgRadial_pos_iff
#print axioms ArithmeticJets.PluricanonicalCapacity.singleLogRadial_pos_iff
#print axioms ArithmeticJets.PluricanonicalCapacity.unweightedPoleRadial_pos_iff
#print axioms ArithmeticJets.PluricanonicalCapacity.radial_weight_hierarchy
#print axioms ArithmeticJets.PluricanonicalCapacity.unweightedPoleRadial_intervalIntegral
#print axioms ArithmeticJets.PluricanonicalCapacity.singleLogRadial_intervalIntegral
#print axioms ArithmeticJets.PluricanonicalCapacity.cgRadial_intervalIntegral
#print axioms ArithmeticJets.PluricanonicalCapacity.prod_lt_one_of_nonneg_of_lt_one
#print axioms ArithmeticJets.PluricanonicalCapacity.cg_polydisk_bound
#print axioms ArithmeticJets.PluricanonicalCapacity.cg_polydisk_pos_iff
#print axioms ArithmeticJets.PluricanonicalCapacity.cg_polydisk_integral_product
#print axioms ArithmeticJets.PluricanonicalCapacity.singleLog_polydisk_tendsto_atTop
#print axioms ArithmeticJets.PluricanonicalCapacity.unweightedPole_polydisk_tendsto_atTop
#print axioms ArithmeticJets.PluricanonicalCapacity.singleLog_polydisk_unbounded
#print axioms ArithmeticJets.PluricanonicalCapacity.finset_prod_le_prod
#print axioms ArithmeticJets.PluricanonicalCapacity.cg_annulus_weight_bounds
#print axioms ArithmeticJets.PluricanonicalCapacity.cg_submean_annulus_eval_le
#print axioms ArithmeticJets.PluricanonicalCapacity.multiset_arch_sup_pos
#print axioms ArithmeticJets.PluricanonicalCapacity.multiset_prod_arch_sandwich
#print axioms ArithmeticJets.PluricanonicalCapacity.adelicLogCapacity_smul_eq
#print axioms ArithmeticJets.PluricanonicalCapacity.adelicLogCapacity_sub_logHeight_bounds
#print axioms ArithmeticJets.PluricanonicalCapacity.adelicLogCapacity_rat_puncture

-- Theory Roadmap #4: Mellin–Landau Positivity, Sparse Hölder-Strip Sampling, & Bohr Means
#print axioms ArithmeticJets.MellinLandau.rampMellinPrimitive_hasDerivAt
#print axioms ArithmeticJets.MellinLandau.rampMellinPrimitive_tendsto_zero
#print axioms ArithmeticJets.MellinLandau.ramp_mellin_integrableOn
#print axioms ArithmeticJets.MellinLandau.ramp_mellin_integral
#print axioms ArithmeticJets.MellinLandau.ramp_mellin_integral_nat
#print axioms ArithmeticJets.MellinLandau.ramp_mellin_vonMangoldt_eq_neg_logDeriv_zeta
#print axioms ArithmeticJets.MellinLandau.mellin_antitone
#print axioms ArithmeticJets.MellinLandau.mellin_midpoint_log_convex
#print axioms ArithmeticJets.MellinLandau.mellin_offaxis_le
#print axioms ArithmeticJets.MellinLandau.sparseLogGrid_step_le
#print axioms ArithmeticJets.MellinLandau.holder_strip_sampling
#print axioms ArithmeticJets.MellinLandau.bohr_mean_cos
#print axioms ArithmeticJets.MellinLandau.bohr_mean_tendsto
#print axioms ArithmeticJets.MellinLandau.intervalIntegral_finset_sum
#print axioms ArithmeticJets.MellinLandau.bohr_trig_poly_amplitude_error
