module

public import ArithmeticJets.RationalIdealSeries
public import ArithmeticJets.RiemannRegularized

/-!
# Extended RH over the rational field

The rational-field instance is equivalent to classical RH. More generally, an
entire Dedekind quotient over the rationals splits the zero condition into two
separate assertions, one for Riemann zeta and one for the quotient.
-/

@[expose] public section

namespace ArithmeticJets.RationalERH

open NumberField

/-- The assertion for a single field, with agreement required only for Re(s) > 1. -/
def FieldERH (F : Type*) [Field F] [NumberField F] : Prop :=
  ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) ∧
    (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

theorem rational_agreement {s : ℂ} (hs : 1 < s.re) :
    regularized s = (s - 1) * dedekindZeta ℚ s := by
  have hn : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [regularized_eq hn, rational_dedekind_eq hs]

/-- Every witness for the rational field has the prescribed value at every point. -/
theorem rational_unique {Z : ℂ → ℂ} (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta ℚ s) :
    Z = regularized :=
  entire_eq hd regularized_entire fun s hs ↦ (he s hs).trans (rational_agreement hs).symm

theorem rational_erh_iff : FieldERH ℚ ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨Z, hd, he, hz⟩
    rw [rational_unique hd he] at hz
    exact regularized_zeros_iff.mp hz
  · exact fun h ↦ ⟨regularized, regularized_entire, fun _ hs ↦ rational_agreement hs,
      regularized_zeros_iff.mpr h⟩

/-- No quotient conjecture is needed for this implication. -/
theorem rh_of_erh (h : ∀ (F : Type) [Field F] [NumberField F], FieldERH F) :
    RiemannHypothesis :=
  rational_erh_iff.mp (h ℚ)

variable (F : Type*) [Field F] [NumberField F]

/-- For any entire quotient satisfying the multiplicative identity over the rationals,
the product with the regularized Riemann zeta is the unique regularization for F. -/
theorem quotient_agreement {g : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta F s)
    {s : ℂ} (hs : 1 < s.re) :
    g s * regularized s = (s - 1) * dedekindZeta F s := by
  rw [rational_agreement hs, mul_left_comm, he s hs]

theorem field_erh_iff_of_quotient {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta F s) :
    FieldERH F ↔ RiemannHypothesis ∧
      ∀ s : ℂ, 0 < s.re → g s = 0 → s.re = 1 / 2 := by
  have hd : Differentiable ℂ (fun s ↦ g s * regularized s) := hg.mul regularized_entire
  have ha := fun (s : ℂ) (hs : 1 < s.re) ↦ quotient_agreement F he hs
  constructor
  · rintro ⟨Z, hZ, hF, hz⟩
    have hu := entire_eq hZ hd fun s hs ↦ (hF s hs).trans (ha s hs).symm
    rw [hu] at hz
    exact ⟨regularized_zeros_iff.mp fun s hs h ↦ hz s hs (mul_eq_zero_of_right _ h),
      fun s hs h ↦ hz s hs (mul_eq_zero_of_left h _)⟩
  · rintro ⟨h, hz⟩
    refine ⟨_, hd, ha, fun s hs hzero ↦ ?_⟩
    exact (mul_eq_zero.mp hzero).elim (hz s hs) (regularized_zeros_iff.mpr h s hs)

/-- Assuming the rational-base instances of the quotient conjecture, the original
all-fields statement separates into classical RH and a zero test for the quotients. -/
theorem erh_iff_of_quotients
    (hq : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta K s) :
    (∀ (K : Type) [Field K] [NumberField K], FieldERH K) ↔
      RiemannHypothesis ∧ ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ),
        Differentiable ℂ g →
        (∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta K s) →
        ∀ s : ℂ, 0 < s.re → g s = 0 → s.re = 1 / 2 := by
  constructor
  · intro h
    exact ⟨rh_of_erh h, fun K _ _ _ hg he ↦ ((field_erh_iff_of_quotient K hg he).mp (h K)).2⟩
  · rintro ⟨h, hz⟩ K _ _
    obtain ⟨g, hg, he⟩ := hq K
    exact (field_erh_iff_of_quotient K hg he).mpr ⟨h, hz K g hg he⟩

end ArithmeticJets.RationalERH
