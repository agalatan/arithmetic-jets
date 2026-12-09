-- ArithmeticJets/Interpolation/Wronskian.lean
module

public import ArithmeticJets.Interpolation.Diameter
public import ArithmeticJets.GlobalWronskian

/-!
# The Wronskian as a coordinate on the primitive quotient

Global attainment makes the normalized Wronskian onto. The Smith computation
shows it is one-to-one, recovering an interpolation test for individual jets.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Polynomial EuclideanDomain UniqueFactorizationMonoid AbcInequalityRationals.AbcStatement

variable {a b c : ℕ}

/-- Subtracting the value at zero removes the freedom to add constants. -/
def centered (a c : ℕ) (f : ℤ → ℤ) := wronskian (fun x ↦ f x - f 0) (a : ℤ) c

theorem centered_dvd (hab : a.Coprime b) (hs : a + b = c)
    (f : jets 1 {0, (a : ℤ), (c : ℤ)}) :
    divRadical ((a : ℤ) * b * c) ∣ centered a c f.val := by
  obtain ⟨D, hD, k, hk⟩ := (global_jet_iff _ _).mp f.property
  have he : centered a c f.val = wronskian D a c := by
    simp [centered, wronskian, hk 0 (by simp), hk a (by simp), hk c (by simp), hD.1]
  rw [he]
  exact integer_wronskian hD (by exact_mod_cast hs) hab.isCoprime

/-- An explicit isomorphism, evaluated on every representative. -/
theorem wronskian_coordinate (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hs : a + b = c) :
    ∃ e : Obstruction 1 {0, (a : ℤ), (c : ℤ)} ≃+ ZMod (naturalRadical (a * b * c)),
      ∀ f, e (project _ _ f) = ↑(centered a c f.val / divRadical ((a : ℤ) * b * c)) := by
  let A : Finset ℤ := {0, (a : ℤ), (c : ℤ)}
  let d := divRadical ((a : ℤ) * b * c)
  let r := naturalRadical (a * b * c)
  have hc : 0 < c := by omega
  have hd : d ≠ 0 := divRadical_ne_zero (by positivity)
  have hs' : (a : ℤ) + b = c := by exact_mod_cast hs
  have hprod : d * (r : ℤ) = (a : ℤ) * b * c := by
    have h := divRadical_mul_radical (a := ((a * b * c : ℕ) : ℤ))
    rw [Int.radical_natCast, Nat.radical_eq_prod_primeFactors, Nat.cast_mul, Nat.cast_mul] at h
    exact h
  let w : jets 1 A →+ ZMod r := {
    toFun f := ↑(centered a c f.val / d)
    map_zero' := by simp [centered, wronskian]
    map_add' := by
      intro f g
      have he : centered a c (f + g).val = centered a c f.val + centered a c g.val := by
        simp only [centered, wronskian, AddSubgroup.coe_add, Pi.add_apply]
        ring
      rw [he, Int.add_ediv_of_dvd_left (centered_dvd hab hs f), Int.cast_add] }
  have hk : polys 1 A ≤ w.ker := by
    rintro f ⟨P, hP⟩
    change (↑(centered a c f.val / d) : ZMod r) = 0
    have hw : (a : ℤ) * b * c ∣ centered a c f.val := by
      have hp := poly_wronskian_dvd hs' (P - C (P.eval 0)) (by simp)
      simpa only [centered, wronskian, hP 0 (by simp [A]), hP a (by simp [A]),
        hP c (by simp [A]), eval_sub, eval_C] using hp
    obtain ⟨t, ht⟩ := hw
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ht, ← hprod, mul_assoc, Int.mul_ediv_cancel_left _ hd]
    exact dvd_mul_right _ _
  let W := QuotientAddGroup.lift (polys 1 A) w hk
  have hsurj : Function.Surjective W := by
    obtain ⟨D, hD, hw⟩ := integer_global_attainment hs' hab.isCoprime
    let f : jets 1 A := ⟨D, (compatible_one A D).mpr (fun x _ y _ ↦ hD.2 x y)⟩
    have hone : W (project 1 A f) = 1 := by
      change (↑(centered a c D / d) : ZMod r) = 1
      have he : centered a c D = d := by simpa [centered, hD.1, d] using hw
      rw [he, Int.ediv_self hd, Int.cast_one]
    intro u
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective u
    exact ⟨t • project 1 A f, by rw [map_zsmul, hone, zsmul_eq_mul, mul_one]⟩
  obtain ⟨e⟩ := primitive_triple ha hb hab hs
  let := obstruction_finite 1 A
  have hinj := (Finite.injective_iff_surjective_of_equiv (f := W) e.toEquiv).mpr hsurj
  exact ⟨AddEquiv.ofBijective W ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end ArithmeticJets.Interpolation
