-- ArithmeticJets/PastenImage.lean
module

public import ArithmeticJets.PastenLogDerivativeAbc

/-!
# Exact image of the additive prime-deformation lattice

The three prime supports are disjoint. After projecting onto the three
derivative values, one primitive row cuts out the additive plane. The gcd
of its two-row minors computes the full Wronskian image.
-/

@[expose] public section

namespace ArithmeticJets.PastenImage

open ArithmeticJets.PastenLogDerivativeAbc Finset

def content (x y z : ℤ) : ℤ := Int.gcd (Int.gcd x y) z

lemma content_dvd (x y z : ℤ) :
    content x y z ∣ x ∧ content x y z ∣ y ∧ content x y z ∣ z :=
  ⟨dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left x y),
   dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right x y), Int.gcd_dvd_right _ _⟩

lemma content_span (x y z t : ℤ) :
    content x y z ∣ t ↔ ∃ i j k : ℤ, t = x*i + y*j + z*k := by
  constructor
  · rintro ⟨u, rfl⟩
    let r : ℤ := Int.gcd x y
    refine ⟨Int.gcdA x y * Int.gcdA r z * u, Int.gcdB x y * Int.gcdA r z * u,
      Int.gcdB r z * u, ?_⟩
    change (↑(Int.gcd r z) : ℤ) * u = _
    rw [Int.gcd_eq_gcd_ab r z]
    have he : r = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
    linear_combination Int.gcdA r z * u * he
  · rintro ⟨i, j, k, rfl⟩
    obtain ⟨hx, hy, hz⟩ := content_dvd x y z
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
      (dvd_mul_of_dvd_left hz _)

def minors (a b A B C : ℤ) := content ((a+b)*A*B) (b*A*C) (a*B*C)

/-- Exact membership, including the rank-one boundary where A or B vanishes. -/
theorem plane_image (a b A B C w : ℤ) (hc : C ≠ 0) :
    (∃ U V : ℤ, A ∣ U ∧ B ∣ V ∧ C ∣ U+V ∧ a*V-b*U = w) ↔
      minors a b A B C ∣ content A B C * w := by
  have hd : content A B C ≠ 0 := by
    unfold content
    exact_mod_cast Int.gcd_ne_zero_right (a := (Int.gcd A B : ℤ)) hc
  constructor
  · rintro ⟨U, V, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, he⟩, rfl⟩
    obtain ⟨i, j, k, h⟩ := (content_span A B C _).mp (dvd_refl _)
    rw [h, minors, content_span]
    refine ⟨i*y-j*x, -i*z-k*x, j*z+k*y, ?_⟩
    linear_combination (a*B*j-b*A*i) * he
  · intro hm
    obtain ⟨i, j, k, h⟩ := (content_span _ _ _ _).mp hm
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨t, ht⟩⟩ := content_dvd A B C
    refine ⟨A*(-v*i-t*j), B*(u*i+t*k), dvd_mul_right _ _, dvd_mul_right _ _,
      ⟨-u*j+v*k, ?_⟩, ?_⟩
    · apply mul_left_cancel₀ hd
      linear_combination (B*i+C*j) * (-hu) + (A*i+C*k) * hv + (A*j-B*k) * ht
    · apply mul_left_cancel₀ hd
      linear_combination -h - a*B*i*hu - b*A*i*hv - (a*B*k+b*A*j)*ht

lemma three_values {a b c : ℕ} (hab : a.Coprime b) (hs : a+b=c) {U V T : ℤ}
    (hu : (derivGcd a : ℤ) ∣ U) (hv : (derivGcd b : ℤ) ∣ V)
    (ht : (derivGcd c : ℤ) ∣ T) :
    ∃ ψ, pastenDeriv ψ a = U ∧ pastenDeriv ψ b = V ∧ pastenDeriv ψ c = T := by
  obtain ⟨f, _, hf⟩ := (pasten_image_eq_multiples a U).mpr hu
  obtain ⟨g, _, hg⟩ := (pasten_image_eq_multiples b V).mpr hv
  obtain ⟨h, _, hh⟩ := (pasten_image_eq_multiples c T).mpr ht
  have hac : a.Coprime c := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hs]; exact Nat.coprime_add_self_right.mpr hab.symm
  let ψ := fun p ↦ if p ∈ a.primeFactors then f p else if p ∈ b.primeFactors then g p else h p
  refine ⟨ψ, (pastenDeriv_congr ?_).trans hf, (pastenDeriv_congr ?_).trans hg,
    (pastenDeriv_congr ?_).trans hh⟩
  · intro p hp
    simp only [ite_eq_left, ψ, hp]
  · intro p hp
    simp only [ψ, ite_eq_left, hp, ite_false,
      disjoint_right.mp (disjoint_primeFactors_of_coprime hab) hp]
  · intro p hp
    simp only [ψ, ite_false, disjoint_right.mp (disjoint_primeFactors_of_coprime hac) hp,
      disjoint_right.mp (disjoint_primeFactors_of_coprime hbc) hp]

/-- Every multiple allowed by the determinantal divisor is attained by integer prime weights. -/
theorem pasten_image {a b c : ℕ} (hab : a.Coprime b) (hs : a+b=c) (hc : 2 ≤ c) (w : ℤ) :
    (∃ ψ, pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b = w) ↔
    minors a b (derivGcd a) (derivGcd b) (derivGcd c) ∣
      content (derivGcd a) (derivGcd b) (derivGcd c) * w := by
  rw [← plane_image _ _ _ _ _ _ (by exact_mod_cast (derivGcd_pos hc).ne')]
  constructor
  · rintro ⟨ψ, hψ, hw⟩
    exact ⟨_, _, derivGcd_dvd_pastenDeriv ψ a, derivGcd_dvd_pastenDeriv ψ b,
      hψ.symm ▸ derivGcd_dvd_pastenDeriv ψ c, hw⟩
  · rintro ⟨U, V, hu, hv, ht, hw⟩
    obtain ⟨ψ, h1, h2, h3⟩ := three_values hab hs hu hv ht
    exact ⟨ψ, by rw [h1, h2, h3], by rw [pastenWronskian, h1, h2, hw]⟩

def step (a b c : ℕ) : ℤ :=
  minors a b (derivGcd a) (derivGcd b) (derivGcd c) /
    content (derivGcd a) (derivGcd b) (derivGcd c)

lemma content_dvd_minors (a b A B C : ℤ) : content A B C ∣ minors a b A B C := by
  obtain ⟨ha, hb, _⟩ := content_dvd A B C
  have hh := (content_span ((a+b)*A*B) (b*A*C) (a*B*C) _).mp (dvd_refl _)
  obtain ⟨i, j, k, he⟩ := hh
  rw [minors, he]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _)

/-- The image is the principal ideal generated by the computed step. -/
theorem step_dvd_iff {a b c : ℕ} (hab : a.Coprime b) (hs : a+b=c) (hc : 2 ≤ c) (w : ℤ) :
    step a b c ∣ w ↔ ∃ ψ, pastenDeriv ψ a + pastenDeriv ψ b = pastenDeriv ψ c ∧
      pastenWronskian ψ a b = w := by
  have hd : content (derivGcd a) (derivGcd b) (derivGcd c) ≠ 0 := by
    unfold content
    exact_mod_cast Int.gcd_ne_zero_right (a := (Int.gcd (derivGcd a) (derivGcd b) : ℤ))
      (show (derivGcd c : ℤ) ≠ 0 by exact_mod_cast (derivGcd_pos hc).ne')
  rw [pasten_image hab hs hc, step, ← mul_dvd_mul_iff_left hd,
    Int.mul_ediv_cancel' (content_dvd_minors _ _ _ _ _)]

end ArithmeticJets.PastenImage
