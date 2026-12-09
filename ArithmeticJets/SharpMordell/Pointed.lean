module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# From disc bounds to pointed families

A good reduction set contains every bad prime. Converting the normalized height back
to the presentation uses the degree of the field tower exactly once.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.SmoothCurve Module NumberField Height IsDedekindDomain

/-- A finite good reduction set bounds the numerator of the conductor. -/
theorem conductor_mul_degree_le {F : Type} [Field F] [NumberField F] {P : Pair F}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : P.IsGoodOutside S) :
    P.conductor * finrank ℚ F ≤
      (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) + Real.log |(discr F : ℝ)| := by
  have sub : P.bad ⊆ S := by
    intro l hl
    exact by_contra fun h ↦ hl (hS l h)
  have hf := S.finite_toSet.subset sub
  have hF : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  unfold Pair.conductor
  rw [div_mul_cancel₀ _ hF.ne', finsum_mem_eq_finite_toFinset_sum _ hf]
  refine add_le_add_left ?_ _
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun l hl ↦ sub (hf.mem_toFinset.mp hl)) (fun l _ _ ↦ Real.log_natCast_nonneg _)

/-- Every pointed family inherits its height inequality from a diagonal disc bound. -/
theorem pointed_of_disc {G : ℕ → ℕ} (hm : DiscMordell G) (lo : WeilOfDiscs)
    (split : SplittingProperties) : ∀ g n : ℕ, 2 < 2 * g + n → PointedHeight g n := by
  intro g n hg Φ ν ν' u v k amp _ hk pres d ε hε
  obtain ⟨c, hc⟩ := lo g n hg Φ ν ν' u v k amp hk pres
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let s := j + d + g + n
  have hs : 1 / ((s : ℝ) + 1) ≤ ε := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hj.le
    exact add_le_add_left (Nat.cast_le.mpr (by unfold s; omega : j ≤ s)) _
  let B : ℝ := |(G s : ℝ) + c| * d
  refine ⟨B, ?_⟩
  intro F E _ _ _ _ _ P σ S hd hgen hS t i a b hp he ha hb
  let w := (logHeight a - logHeight b) / (k * (finrank ℚ E : ℝ))
  have hw : Φ.HasHeight u v k n P w :=
    ⟨E, inferInstance, inferInstance, inferInstance, σ, t, i, a, b, hp, he, ha, hb, rfl⟩
  have hn := (split F P E).1 n σ
  have hdisc := hm s F P (by unfold s; omega) (by unfold s; omega)
  have hcmp := hc F P w hgen hw _ hdisc
  have hF : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hE : 0 < (finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let A := (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) + Real.log |(discr F : ℝ)|
  have hA : 0 ≤ A := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) ?_
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hmain : w * finrank ℚ F ≤ bound S (1 + ε) (1 + ε) B := by
    calc
      _ ≤ ((1 + 1 / (s + 1 : ℝ)) * P.conductor + G s + c) * finrank ℚ F :=
        mul_le_mul_of_nonneg_right hcmp hF.le
      _ = (1 + 1 / (s + 1 : ℝ)) * (P.conductor * finrank ℚ F) +
          (G s + c) * finrank ℚ F := by ring
      _ ≤ (1 + ε) * A + B := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left (conductor_mul_degree_le hS) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by gcongr) hA)
        · exact mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hd) hF.le (abs_nonneg _)
      _ = _ := by unfold A bound; ring
  have hpos : 0 < (k : ℝ) * finrank ℚ E := by positivity
  refine ((div_le_iff₀ hpos).mp ((le_div_iff₀ hF).mpr hmain)).trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  calc
    _ = (bound S (1 + ε) (1 + ε) B / finrank ℚ F * finrank ℚ F) *
        (k * (finrank F E : ℝ)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hF.ne', mul_comm]

end SharpMordellConjecture
