-- ArithmeticJets/Interpolation/Diameter.lean
module

public import ArithmeticJets.Interpolation.Triple
public import ArithmeticJets.Interpolation.Deletion
public import ArithmeticJets.AbcAndRidoutBridges

/-!
# An exact diameter criterion for the archived rational abc inequality

The exponent is the least positive multiplier making all compatible data interpolable
by integral polynomials. Restriction makes it monotone under divisibility. For three
sites it is the gcd of their gaps times the radical of the gap product.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset UniqueFactorizationMonoid AbcInequalityRationals.AbcStatement

noncomputable section

theorem primitive_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hs : a + b = c) :
    Nonempty (Obstruction 1 {0, (a : ℤ), (c : ℤ)} ≃+ ZMod (naturalRadical (a * b * c))) := by
  have hc : 0 < c := by omega
  have hd : (c : ℤ) - a = b := by omega
  have hg : content 0 a c = 1 := by
    simp only [content, sub_zero, Int.natAbs_natCast]
    rw [← hs, add_comm, Nat.gcd_add_self_right, hab.gcd_eq_one]
  have hr : radical (gapProduct 0 a c) = naturalRadical (a * b * c) := by
    simp only [gapProduct, sub_zero, hd, Int.natAbs_natCast]
    rw [mul_right_comm, Nat.radical_eq_prod_primeFactors]
    rfl
  have h := triple_smith (x := 0) (y := a) (z := c) (by omega) (by omega) (by omega)
  rw [hg, hr, one_mul, radical_one] at h
  obtain ⟨e⟩ := h
  exact ⟨e.trans AddEquiv.uniqueProd⟩

theorem primitive_multiplier {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hs : a + b = c) : multiplier 1 {0, (a : ℤ), (c : ℤ)} = naturalRadical (a * b * c) := by
  obtain ⟨e⟩ := primitive_triple ha hb hab hs
  exact (Nat.dvd_antisymm (AddMonoidHom.exponent_dvd e.symm.surjective)
    (AddMonoidHom.exponent_dvd e.surjective)).trans (ZMod.exponent _)

/-- Scale back from a primitive triple, retaining every common prime in the radical. -/
theorem scaled_bound {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (h : NaturalInequalityAt ε K)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = c) :
    (c : ℝ) ≤ K * ((a.gcd b * radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hgu : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgv : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hgc : g * (u + v) = c := by rw [mul_add, hgu, hgv, hs]
  have hprim := h u v (u + v) hu hv (Nat.coprime_div_gcd_div_gcd hg) rfl
  let r := radical (u * v * (u + v))
  have hr : r ∣ radical (a * b * c) := by
    have hc : 0 < c := by omega
    apply radical_dvd_radical _ (by positivity)
    exact mul_dvd_mul (mul_dvd_mul ⟨g, by rw [mul_comm, hgu]⟩ ⟨g, by rw [mul_comm, hgv]⟩)
      ⟨g, by rw [mul_comm, hgc]⟩
  rw [naturalRadical, ← Nat.radical_eq_prod_primeFactors] at hprim
  have hpow := Real.self_le_rpow_of_one_le (show (1 : ℝ) ≤ g by exact_mod_cast hg)
    (show (1 : ℝ) ≤ 1 + ε by linarith)
  have hle : (g : ℝ) * r ≤ ((a.gcd b * radical (a * b * c) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left g (Nat.le_of_dvd (Nat.radical_pos _) hr))
  calc
    (c : ℝ) = g * ((u + v : ℕ) : ℝ) := by rw [← Nat.cast_mul, hgc]
    _ ≤ (g : ℝ) * (K * (r : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_left hprim (by positivity)
    _ = K * ((g : ℝ) * (r : ℝ) ^ (1 + ε)) := by ring
    _ ≤ K * (((g : ℝ) * r) ^ (1 + ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) hK
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by positivity)) hK

/-- Diameter of an integer configuration, with value zero on the empty set. -/
def width (A : Finset ℤ) : ℕ := A.sup fun x ↦ A.sup fun z ↦ (z - x).natAbs

theorem width_le_of_ends {A : Finset ℤ} {x z : ℤ}
    (hl : ∀ u ∈ A, x ≤ u) (hr : ∀ u ∈ A, u ≤ z) : width A ≤ (z - x).natAbs := by
  apply Finset.sup_le
  intro u hu
  apply Finset.sup_le
  intro v hv
  have := hl u hu
  have := hr u hu
  have := hl v hv
  have := hr v hv
  omega

/-- A third site between the extreme sites suffices to control the whole diameter. -/
theorem diameter_bound {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (h : NaturalInequalityAt ε K)
    (A : Finset ℤ) (hA : 3 ≤ A.card) :
    (width A : ℝ) ≤ K * (multiplier 1 A : ℝ) ^ (1 + ε) := by
  have hn := card_pos.mp (show 0 < A.card by omega)
  let x := A.min' hn
  let z := A.max' hn
  have hx : x ∈ A := A.min'_mem hn
  have hz : z ∈ A := A.max'_mem hn
  obtain ⟨y, hy, hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x, z} : Finset ℤ).card < A.card from lt_of_le_of_lt card_le_two hA)
  simp only [mem_insert, mem_singleton, not_or] at hne
  have hxy : x < y := lt_of_le_of_ne (A.min'_le y hy) (Ne.symm hne.1)
  have hyz : y < z := lt_of_le_of_ne (A.le_max' y hy) hne.2
  have hxz := hxy.trans hyz
  have hw : width A ≤ (z - x).natAbs :=
    width_le_of_ends (fun u hu ↦ A.min'_le u hu) (fun u hu ↦ A.le_max' u hu)
  have hd := multiplier_dvd 1 (show ({x, y, z} : Finset ℤ) ⊆ A by
    exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  have he : multiplier 1 {x, y, z} = _ := triple_exponent hxy.ne' hxz.ne' hyz.ne'
  rw [he] at hd
  have hs : (y - x).natAbs + (z - y).natAbs = (z - x).natAbs := by omega
  have hh := scaled_bound hε hK h (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy.ne'))
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hyz.ne')) hs
  have hg : content x y z = Nat.gcd (y - x).natAbs (z - y).natAbs := by
    rw [content, ← hs, add_comm, Nat.gcd_add_self_right]
  rw [hg, gapProduct, mul_right_comm (y - x).natAbs] at hd
  exact (Nat.cast_le.mpr hw).trans (hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr
      (Nat.le_of_dvd (multiplier_pos _ _) hd)) (by positivity)) hK))

/-- Uniform in the cardinality, signs, location and common divisor of the sites. -/
def DiameterBound (ε K : ℝ) : Prop :=
  ∀ A : Finset ℤ, 3 ≤ A.card → (width A : ℝ) ≤ K * (multiplier 1 A : ℝ) ^ (1 + ε)

theorem abc_iff_diameter {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    NaturalInequalityAt ε K ↔ DiameterBound ε K := by
  refine ⟨diameter_bound hε hK, ?_⟩
  intro h a b c ha hb hab hs
  let A : Finset ℤ := {0, (a : ℤ), (c : ℤ)}
  have hA : 3 ≤ A.card := by
    have h₀ : (0 : ℤ) ∉ ({(a : ℤ), (c : ℤ)} : Finset ℤ) := by simp; omega
    unfold A
    rw [card_insert_of_notMem h₀, card_pair (by omega : (a : ℤ) ≠ c)]
  have hw : c ≤ width A := by
    have hl := le_sup (s := A) (f := fun z : ℤ ↦ (z - 0).natAbs) (b := (c : ℤ)) (by simp [A])
    have hr := le_sup (s := A) (f := fun x ↦ A.sup fun z ↦ (z - x).natAbs)
      (b := 0) (by simp [A])
    simpa [width] using hl.trans hr
  have he : multiplier 1 A = _ := primitive_multiplier ha hb hab hs
  exact (Nat.cast_le.mpr hw).trans (by rw [← he]; exact h A hA)

/-- The archived quantifiers, exponent and tower are unchanged. The bound is open. -/
theorem alpoge_iff_diameter : AbcInequalityRationals.Statement ↔
    ∀ n : ℕ, DiameterBound (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ) :=
  forall_congr' fun _ ↦ abc_iff_diameter (by positivity) (by positivity)

end

end ArithmeticJets.Interpolation
