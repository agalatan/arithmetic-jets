module

public import ArithmeticJets.FueterSearch
public import ArithmeticJets.FueterExponents

/-!
# Testing odd-power collisions by reflected differences

A positive difference has a representative in a triangular half of the signed
box. The two sides of the collision equation can be enumerated independently.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- Positive power gaps in the signed box, represented on the side where x + y ≥ 0. -/
def positiveGaps (n R : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) R).biUnion fun x ↦
    (Finset.Icc (-x) (x - 1)).image fun y ↦ x ^ n - y ^ n

/-- Reflection in x + y = 0 preserves each odd power gap and keeps both endpoints in the box. -/
theorem mem_positiveGaps {n R : ℕ} (hn : Odd n) {t : ℤ} :
    t ∈ positiveGaps n R ↔
      ∃ x y : ℤ, |x| ≤ (R : ℤ) ∧ |y| ≤ (R : ℤ) ∧ y < x ∧ x ^ n - y ^ n = t := by
  simp only [positiveGaps, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, abs_le]
  constructor
  · rintro ⟨x, hx, y, hy, ht⟩
    exact ⟨x, y, by omega, by omega, by omega, ht⟩
  rintro ⟨x, y, hx, hy, hxy, ht⟩
  by_cases h : 0 ≤ x + y
  · exact ⟨x, by omega, y, by omega, ht⟩
  · refine ⟨-y, by omega, -x, by omega, ?_⟩
    rw [hn.neg_pow, hn.neg_pow, neg_sub_neg, ht]

/-- At most R(R+1) positive differences are needed, even before comparing the two sets. -/
theorem positiveGaps_card_le (n R : ℕ) : (positiveGaps n R).card ≤ R * (R + 1) := by
  induction R with
  | zero => simp [positiveGaps]
  | succ R ih =>
    have hrow : Finset.Icc (1 : ℤ) (R.succ : ℤ) =
        insert (R.succ : ℤ) (Finset.Icc (1 : ℤ) R) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold positiveGaps at ih ⊢
    rw [hrow, Finset.biUnion_insert]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le ih).trans ?_)
    rw [Int.card_Icc]
    calc
      _ = 2 * (R + 1) + R * (R + 1) := by congr 1; omega
      _ ≤ (R + 1) * (R + 1 + 1) := by apply le_of_eq; ring

/-- No positive difference is three times another in this box. -/
def gapTest (n R : ℕ) : Prop :=
  Disjoint (positiveGaps n R) ((positiveGaps n R).image (3 * ·))

/-- The two finite sets detect every signed collision, including reversed inputs. -/
theorem gapTest_iff {n R : ℕ} (hn : Odd n) :
    gapTest n R ↔ ∀ a b c d : ℤ, size a b c d ≤ (R : ℤ) →
      a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n → a = c := by
  rw [gapTest, Finset.disjoint_left]
  constructor
  · intro ht a b c d hs he
    simp only [size, max_le_iff] at hs
    have hu (x y u v : ℤ) (hx : |x| ≤ (R : ℤ)) (hy : |y| ≤ (R : ℤ))
        (hu : |u| ≤ (R : ℤ)) (hv : |v| ≤ (R : ℤ)) (h : y < x)
        (heq : x ^ n - y ^ n = 3 * (u ^ n - v ^ n)) : False := by
      have hp := hn.pow_lt_pow.mpr h
      have hvu := hn.pow_lt_pow.mp (show v ^ n < u ^ n by linarith)
      exact ht ((mem_positiveGaps hn).mpr ⟨x, y, hx, hy, h, rfl⟩)
        (Finset.mem_image.mpr ⟨_, (mem_positiveGaps hn).mpr ⟨u, v, hu, hv, hvu, rfl⟩, heq.symm⟩)
    rcases lt_trichotomy a c with h | h | h
    · exact (hu c a b d hs.1.2 hs.1.1 hs.2.1 hs.2.2 h (by linarith)).elim
    · exact h
    exact (hu a c d b hs.1.1 hs.1.2 hs.2.2 hs.2.1 h (by linarith)).elim
  · intro h t ht ht'
    obtain ⟨a, c, ha, hc, hca, rfl⟩ := (mem_positiveGaps hn).mp ht
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp ht'
    obtain ⟨d, b, hd, hb, _, rfl⟩ := (mem_positiveGaps hn).mp hs
    exact hca.ne' (h a b c d (max_le (max_le ha hc) (max_le hb hd)) (by linarith))

/-- An exceptional rational point of height at most R yields a nontrivial integer
collision inside the box of radius R. -/
theorem exceptional_box_failure {n R : ℕ} (hn : Odd n) (hn2 : 2 ≤ n) {x : Fin 4 → ℚ}
    (hx : exceptional n x) (hR : Height.mulHeight x ≤ R) :
    ∃ a b c d : ℤ, size a b c d ≤ (R : ℤ) ∧ a ^ n + 3 * b ^ n = c ^ n + 3 * d ^ n ∧ a ≠ c := by
  obtain ⟨a, b, c, d, hne, he, hu⟩ := offLines_integer_collision hn hn2 x hx.1 hx.2
  refine ⟨a, b, c, d, by exact_mod_cast hu.trans hR, he, ?_⟩
  rintro rfl
  exact hne (Prod.ext rfl (hn.pow_inj.mp (by dsimp; linarith)))

/-- Rational injectivity certifies all the finite difference tests. -/
theorem separates_gapTest {n : ℕ} (hn : Odd n) (h : separates n) (R : ℕ) : gapTest n R := by
  apply (gapTest_iff hn).mpr
  intro a b c d _ he
  have hh := h (a₁ := (a, b)) (a₂ := (c, d)) (by dsimp; exact_mod_cast he)
  have heq : (a : ℚ) = c := congrArg Prod.fst hh
  exact_mod_cast heq

/-- An exceptional point invalidates every test reaching its projective height. -/
theorem exceptional_not_gapTest {n R : ℕ} (hn : Odd n) (hn2 : 2 ≤ n) {x : Fin 4 → ℚ}
    (hx : exceptional n x) (hR : Height.mulHeight x ≤ R) : ¬ gapTest n R := by
  obtain ⟨a, b, c, d, hs, he, hac⟩ := exceptional_box_failure hn hn2 hx hR
  exact fun ht ↦ hac ((gapTest_iff hn).mp ht a b c d hs he)

/-- Unconditional criterion at an individual odd exponent, with no bound on the radii. -/
theorem separates_iff_gapTests {n : ℕ} (hn : Odd n) (hn2 : 2 ≤ n) :
    separates n ↔ ∀ R, gapTest n R := by
  refine ⟨separates_gapTest hn, fun ht ↦ ?_⟩
  rw [separates, injective_iff_no_offLines hn hn2]
  rintro ⟨x, hs, hoff⟩
  exact exceptional_not_gapTest hn hn2 (x := x) ⟨hs, hoff⟩ (Nat.le_ceil _) (ht _)

/-- Select minimal exponents in the finite interval and use a separate radius for each. -/
def differenceSearch (B T : ℕ) (r : ℕ → ℕ) : Prop :=
  ∀ n ∈ Finset.Ico B T, Odd n →
    (Nat.Prime n ∨ (n < B ^ 2 ∧ ∀ d ∈ Finset.range n, d ∣ n → d < B)) →
    n < 2 * r n → gapTest n (r n)

/-- Under the supplied four-term height bound, only finitely many tests are needed. -/
theorem injective_iff_differenceSearch (h : FourTermEquation.Statement) {B : ℕ} (hb : 7 ≤ B) :
    (∀ n, Odd n → B ≤ n → separates n) ↔ differenceSearch B ⌈budget⌉₊ radius := by
  constructor
  · intro hs n hn ho _ _
    exact separates_gapTest ho (hs n ho (Finset.mem_Ico.mp hn).1) _
  intro ht
  apply (minimal_exponents (by omega : 2 ≤ B)).mpr
  intro n ho hB hm
  have hn := hb.trans hB
  have hn2 : 2 ≤ n := by omega
  rw [separates, injective_iff_no_offLines ho hn2]
  rintro ⟨x, hs, hoff⟩
  have hx : exceptional n x := ⟨hs, hoff⟩
  have hr := height_le_radius h hn le_rfl ho hx
  have hl := offLines_height ho hn2 x hs hoff
  have hnR : n < 2 * radius n := by
    exact_mod_cast (show (n : ℝ) < 2 * radius n by linarith)
  apply exceptional_not_gapTest ho hn2 hx hr
  apply ht n (Finset.mem_Ico.mpr ⟨hB, exponent_lt_ceiling h hn ho hx⟩) ho _ hnR
  exact hm.imp_right fun h' ↦
    ⟨h'.1, fun d hd hdn ↦ h'.2 d hdn (Finset.mem_range.mp hd)⟩

/-- The exact archive cutoff is inclusive and starts the six iterations at 421. -/
theorem explicit_iff_differenceSearch (h : FourTermEquation.Statement) :
    FueterPolyaExplicit.Statement ↔
      differenceSearch ((fun t : ℕ => 2 ^ t)^[6] 421) ⌈budget⌉₊ radius := by
  have hB (k : ℕ) : 7 ≤ (fun t : ℕ => 2 ^ t)^[k] 421 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  exact injective_iff_differenceSearch h (hB 6)

end ArithmeticJets.FueterPolya
