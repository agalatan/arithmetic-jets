module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Localization.Integer

/-!
# Common integral coordinates for projective height

Clear one denominator over the ground field. The same choice, mapped to any
extension, represents the extended tuple up to projective scaling.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.DifferenceHeight

open NumberField Height Module
open scoped nonZeroDivisors

variable {ι K L : Type} [Finite ι] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- One nonzero scalar makes all entries integral, including when the index type is empty. -/
theorem integral_coordinates (x : ι → K) :
    ∃ (d : K) (z : ι → 𝓞 K), d ≠ 0 ∧ (fun i ↦ (z i : K)) = d • x := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x
  choose z hz using hb
  refine ⟨algebraMap (𝓞 K) K b.val, z, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.property)
  · funext i
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact hz i

/-- It suffices to check multiplicative height scaling on nonzero integral tuples. -/
theorem extend_integral_height
    (h : ∀ z : ι → 𝓞 K, z ≠ 0 →
      mulHeight (fun i ↦ algebraMap K L (z i)) =
        mulHeight (fun i ↦ (z i : K)) ^ finrank K L)
    (x : ι → K) :
    mulHeight (fun i ↦ algebraMap K L (x i)) = mulHeight x ^ finrank K L := by
  by_cases hx : x = 0
  · subst x
    simp [show (fun _ : ι ↦ (0 : L)) = 0 from rfl]
  obtain ⟨d, z, hd, hz⟩ := integral_coordinates x
  have hn : z ≠ 0 := by
    intro he
    have hz' : d • x = 0 := hz.symm.trans (by simp [he]; rfl)
    exact hx ((smul_eq_zero.mp hz').resolve_left hd)
  have he : (fun i ↦ algebraMap K L (z i)) =
      algebraMap K L d • (fun i ↦ algebraMap K L (x i)) := by
    funext i
    have hi : (z i : K) = d * x i := congrFun hz i
    rw [hi, map_mul, Pi.smul_apply, smul_eq_mul]
  have hm := h z hn
  have hd' : algebraMap K L d ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd
  rwa [he, hz, mulHeight_smul_eq_mulHeight _ hd', mulHeight_smul_eq_mulHeight _ hd] at hm

end ArithmeticJets.DifferenceHeight
