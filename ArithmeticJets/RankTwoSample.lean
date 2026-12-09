-- ArithmeticJets/RankTwoSample.lean
module

public import ArithmeticJets.SkolemSimple
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import ArithmeticJets.RankTwoPeriod

/-! # Lifting sampled frequencies through the shift -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.RankTwo

open ArithmeticJets.Skolem SkolemPositivity.Arithmetic.Roth.Subspace Polynomial Module

/-- A pure exponential on a progression comes from a root of the original recurrence.
Evaluation at the residue shows that the minimal polynomial of the powered shift
vanishes at the sampled frequency. Spectral mapping then lifts it, even at stride zero. -/
theorem inherited_root {k : ℕ} (a : Fin k → ℤ) (L r : ℕ) {b : ℂ}
    (h : ∃ x : solutions a, ∀ m : ℕ, x.val (L * m + r) = b ^ m) :
    ∃ z : ℂ, Polynomial.aeval z (recurrenceCharPoly a) = 0 ∧ z ^ L = b := by
  obtain ⟨x, hx⟩ := h
  let T : End ℂ (solutions a) := shift.restrict (shift_solution a)
  let : FiniteDimensional ℂ (solutions a) := (solutions_finite a).1
  have hx0 : x ≠ 0 := by
    intro he
    have hr : x.val r = 1 := by simpa using hx 0
    rw [he] at hr
    exact zero_ne_one hr
  let : Nontrivial (solutions a) := ⟨x, 0, hx0⟩
  have iter (n m : ℕ) : ((T ^ n) x).val m = x.val (m + n) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change ((T ^ n) x).val (m + 1) = _
      rw [ih, show m + 1 + n = m + (n + 1) by omega]
  have sampled (j : ℕ) : (((T ^ L) ^ j) x).val r = b ^ j := by
    rw [← pow_mul, iter, Nat.add_comm, hx]
  have hspec : b ∈ spectrum ℂ (T ^ L) := by
    rw [← End.hasEigenvalue_iff_mem_spectrum, End.hasEigenvalue_iff_isRoot, IsRoot.def]
    have he := congrArg (fun U : End ℂ (solutions a) ↦ (U x).val r)
      (minpoly.aeval ℂ (T ^ L))
    rw [eval_eq_sum_range]
    rw [aeval_eq_sum_range] at he
    simpa only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, sampled, LinearMap.zero_apply,
      Submodule.coe_zero, Pi.zero_apply] using he
  rw [spectrum.map_pow_of_nonempty
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ T) L] at hspec
  obtain ⟨z, hz, hpow⟩ := hspec
  refine ⟨z, ?_, hpow⟩
  have hr := End.isRoot_of_hasEigenvalue (End.hasEigenvalue_iff_mem_spectrum.mpr hz)
  have hd : minpoly ℂ T ∣ (recurrenceCharPoly a).map (algebraMap ℚ ℂ) :=
    minpoly.dvd ℂ T (annihilate a)
  rw [← eval_map_algebraMap]
  exact dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hr).trans hd)

open ArithmeticJets.Skolem SkolemPositivity.Arithmetic.Roth.Subspace Polynomial

/-- The order bounds the splitting-field degree even if the recurrence is not minimal. -/
theorem recurrence_monic_degree {k : ℕ} (a : Fin k → ℤ) :
    (recurrenceCharPoly a).Monic ∧ (recurrenceCharPoly a).natDegree = k := by
  have hd := degree_sum_fin_lt (fun i : Fin k ↦ (a i : ℚ))
  unfold recurrenceCharPoly
  refine ⟨monic_X_pow_sub hd, ?_⟩
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rwa [degree_X_pow]

/-- Subtract a multiple of the shifted solution to isolate a single sampled frequency. -/
theorem isolate_sample {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsLinearRecurrence a u)
    {L r : ℕ} {a₁ a₂ A B : ℂ} (hne : a₁ ≠ a₂) (hA : A ≠ 0)
    (hx : ∀ m : ℕ, (u (L * m + r) : ℂ) = A * a₁ ^ m + B * a₂ ^ m) :
    ∃ x : solutions a, ∀ m : ℕ, x.val (L * m + r) = a₁ ^ m := by
  let v : SeqC := fun n ↦ (u n : ℂ)
  let w : SeqC := fun n ↦ (u (L + n) : ℂ)
  have hv : v ∈ solutions a := by
    intro m
    simpa [v] using congrArg (Int.cast : ℤ → ℂ) (hu m)
  have hw : w ∈ solutions a := by
    intro m
    simpa [w, Nat.add_assoc] using congrArg (Int.cast : ℤ → ℂ) (hu (L + m))
  let c := A * (a₁ - a₂)
  have hc : c ≠ 0 := mul_ne_zero hA (sub_ne_zero.mpr hne)
  refine ⟨⟨_, (solutions a).smul_mem c⁻¹ ((solutions a).sub_mem hw
    ((solutions a).smul_mem a₂ hv))⟩, ?_⟩
  intro m
  change c⁻¹ * ((u (L + (L * m + r)) : ℂ) - a₂ * (u (L * m + r) : ℂ)) = _
  rw [show L + (L * m + r) = L * (m + 1) + r by ring, hx, hx, pow_succ, pow_succ]
  rw [← div_eq_inv_mul, div_eq_iff hc]
  unfold c
  ring

/-- The two surviving frequencies on a Skolem class have non-torsion quotient. -/
theorem sampled_nontorsion {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) (hu : IsLinearRecurrence a u)
    {r : ℕ} {a₁ a₂ A B : ℂ} (ha : a₁ ≠ 0) (hb : a₂ ≠ 0) (hne : a₁ ≠ a₂)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hx : ∀ m : ℕ, (u (skolemPeriod k * m + r) : ℂ) = A * a₁ ^ m + B * a₂ ^ m) :
    ∀ n : ℕ, 0 < n → (a₁ / a₂) ^ n ≠ 1 := by
  obtain ⟨z, hz, hzL⟩ := inherited_root a (skolemPeriod k) r (isolate_sample a u hu hne hA hx)
  obtain ⟨w, hw, hwL⟩ := inherited_root a (skolemPeriod k) r
    (isolate_sample a u hu hne.symm hB (B := A) fun m ↦ (hx m).trans (add_comm _ _))
  have hL : skolemPeriod k ≠ 0 := Nat.factorial_ne_zero _
  have hz0 : z ≠ 0 := by
    intro h
    exact ha (hzL.symm.trans (by rw [h, zero_pow hL]))
  have hw0 : w ≠ 0 := by
    intro h
    exact hb (hwL.symm.trans (by rw [h, zero_pow hL]))
  obtain ⟨hmon, hdeg⟩ := recurrence_monic_degree a
  rw [← hzL, ← hwL] at hne ⊢
  apply ratio_not_torsion (k := k) hz0 hw0 _ hne
  intro n hr hn
  rw [← hdeg]
  exact root_ratio_degree (mem_rootSet.mpr ⟨hmon.ne_zero, hz⟩)
    (mem_rootSet.mpr ⟨hmon.ne_zero, hw⟩) hr hn

end ArithmeticJets.RankTwo
