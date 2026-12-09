-- ArithmeticJets/OcticTheta.lean
module

public import ArithmeticJets.OcticEmbeddings
public import ArithmeticJets.RadicalLattice

/-!
# Strict theta separation of two Gassmann-equivalent number fields

We sum over the full rings of integers with all eight embeddings, including
both members of every conjugate pair. The scale t is arbitrary and positive.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open NumberField Real

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {B : PowerBasis ℚ K} {D : PowerBasis ℚ L}

def fieldTheta (K : Type) [Field K] [NumberField K] (t : ℝ) :=
  ∑' x : 𝓞 K, exp (-π * t * lengthSq (x : K))

lemma diagonal_series (v : Fin 8 → K) (w : Fin 8 → ℝ)
    (hi : ∀ i, IsIntegral ℤ (v i))
    (hs : ∀ x : K, IsIntegral ℤ x → x ∈ Submodule.span ℤ (Set.range v))
    (hw : ∀ i, 0 < w i)
    (hl : ∀ z : Fin 8 → ℤ, lengthSq (∑ i, z i • v i) = 8 * ∑ i, w i * (z i : ℝ)^2)
    (t : ℝ) :
    fieldTheta K t = ∑' z : Fin 8 → ℤ, gaussian (fun i ↦ (t*8) * w i) z := by
  let f (z : Fin 8 → ℤ) : 𝓞 K :=
    ⟨∑ i, z i • v i, IsIntegral.sum _ (fun i _ ↦ (hi i).smul (z i))⟩
  have inj : Function.Injective f := by
    intro x y he
    have hxy : ∑ i, x i • v i = ∑ i, y i • v i :=
      congrArg (fun a : 𝓞 K ↦ (a : K)) he
    have h := hl (x-y)
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hxy, sub_self] at h
    have hz : (∑ i, w i * ((↑(x i - y i) : ℝ))^2) = 0 := by
      simp only [lengthSq, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero] at h
      linarith
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))).mp hz
    funext i
    have h0 := (mul_eq_zero.mp (hh i (Finset.mem_univ _))).resolve_left (hw i).ne'
    exact sub_eq_zero.mp (by exact_mod_cast (sq_eq_zero_iff.mp h0))
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hs x x.property)
    exact ⟨z, RingOfIntegers.ext hz⟩
  let e := Equiv.ofBijective f ⟨inj, sur⟩
  rw [fieldTheta, ← e.tsum_eq]
  refine tsum_congr fun z ↦ ?_
  change exp (-π * t * lengthSq (∑ i, z i • v i)) = _
  rw [hl, gaussian]
  simp only [mul_assoc, ← Finset.mul_sum]

lemma left_length (H : Pure B 6) {r : ℝ} (hr : 0 < r) (hr4 : r^4 = 6)
    (z : Fin 8 → ℤ) :
    lengthSq (∑ i, z i • B.gen^i.val) = 8 * ∑ i, r^i.val * (z i : ℝ)^2 := by
  apply length_combination (fun i : Fin 8 ↦ B.gen^i.val) (fun i ↦ r^i.val) _ _ z
  · intro i j hij
    exact gram_off H (fun i ↦ B.gen^i.val) (fun φ ψ u he k ↦ by
      simp only [map_pow, he, mul_pow]) hij
  · intro i
    apply gram_diag H
    intro φ
    have h : ‖φ B.gen‖^2 = r := by
      apply (pow_left_inj₀ (by positivity) hr.le (by norm_num : 4 ≠ 0)).mp
      rw [← pow_mul, ← norm_pow, H.emb_pow, hr4]
      norm_num
    rw [map_pow, norm_pow, ← pow_mul, Nat.mul_comm, pow_mul, h]

lemma right_length (H : Pure D 96) {r : ℝ} (hr : 0 < r) (hr4 : r^4 = 6)
    (z : Fin 8 → ℤ) :
    lengthSq (∑ i, z i • axis D.gen i) = 8 * ∑ i, twist 4 r i.val * (z i : ℝ)^2 := by
  apply length_combination (axis D.gen) (fun i ↦ twist 4 r i.val) _ _ z
  · intro i j hij
    exact gram_off H (axis D.gen) (fun φ ψ u he k ↦ by
      simp only [axis, map_div₀, map_pow, he, mul_pow, map_natCast, mul_div_assoc]) hij
  · intro i
    apply gram_diag H
    intro φ
    have h : ‖φ D.gen‖^2 = 2*r := by
      apply (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp
      rw [← pow_mul, ← norm_pow, H.emb_pow, mul_pow, hr4]
      norm_num
    rw [axis, map_div₀, map_natCast, map_pow, norm_div, norm_pow, div_pow, ← pow_mul,
      Nat.mul_comm, pow_mul, h, Complex.norm_natCast]
    fin_cases i <;> norm_num [denom, twist] <;> ring

theorem octic_strict (H : Pure B 6) (G : Pure D 96) {t : ℝ} (ht : 0 < t) :
    fieldTheta L t < fieldTheta K t := by
  let r := √(√6)
  have hr : 0 < r := by unfold r; positivity
  have hr4 : r^4 = 6 := by
    unfold r
    rw [pow_mul (√(√6)) 2 2, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
  rw [diagonal_series (axis D.gen) (fun i ↦ twist 4 r i.val) (axis_integral G)
      (fun _ hx ↦ axis_span G hx) (fun i ↦ twist_pos hr _ _) (right_length G hr hr4),
    diagonal_series (fun i ↦ B.gen^i.val) (fun i ↦ r^i.val) (fun i ↦ H.integral.pow _)
      (fun _ hx ↦ left_span H hx) (fun i ↦ pow_pos hr _) (left_length H hr hr4)]
  exact radical_lattice_strict (h := 4) (by norm_num) (by norm_num) (by positivity) hr
    (by rw [hr4]; norm_num)

/-- A pair of degree-eight fields with identical Galois permutation characters
and strictly ordered Minkowski theta functions at every positive argument. -/
theorem exists_gassmann_strict :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : NumberField F) (_ : NumberField E)
      (P : PowerBasis ℚ F) (Q : PowerBasis ℚ E),
      Pure P 6 ∧ Pure Q 96 ∧ Gassmann F E ∧ ∀ t : ℝ, 0 < t → fieldTheta E t < fieldTheta F t := by
  obtain ⟨F, f, nf, P, H⟩ := exists_pure (a := 6) prime2 (by norm_num) (by norm_num)
  obtain ⟨E, e, ne, Q, G⟩ := exists_pure (a := 96) prime3 (by norm_num) (by norm_num)
  exact ⟨F, E, f, e, nf, ne, P, Q, H, G, octic_gassmann H G, fun _ ↦ octic_strict H G⟩

/-- Positive Minkowski squared lengths, with both complex embeddings in each pair. -/
def positiveSpectrum (K : Type) [Field K] [NumberField K] : Set ℝ :=
  {s | 0 < s ∧ ∃ x : 𝓞 K, lengthSq (x : K) = s}

lemma twist_gap {r : ℝ} (hr : 1 < r) (hr4 : r^4 = 6) {j : ℕ} (hj : j ≠ 0) :
    r < twist 4 r j := by
  have hp := zero_lt_one.trans hr
  have hjr : r ≤ r^j := le_self_pow₀ hr.le hj
  unfold twist
  split
  · have h : 1 < j := by omega
    simpa using (pow_lt_pow_right₀ hr h)
  split
  · linarith
  · have h : 5 ≤ j := by omega
    have hh := pow_le_pow_right₀ hr.le h
    rw [show r^5 = 6*r by rw [pow_succ, hr4]] at hh
    linarith

/-- The first non-rational length in the left field is absent from the right field. -/
theorem octic_shell (H : Pure B 6) (G : Pure D 96) :
    8 * √(√6) ∈ positiveSpectrum K ∧ 8 * √(√6) ∉ positiveSpectrum L := by
  let r := √(√6)
  have hr : 0 < r := by unfold r; positivity
  have hr4 : r^4 = 6 := by
    unfold r
    rw [pow_mul (√(√6)) 2 2, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
  have h1 : 1 < r := by
    by_contra! h
    have := pow_le_pow_left₀ hr.le h 4
    norm_num [hr4] at this
  have h2 : r < 2 := by
    by_contra! h
    have := pow_le_pow_left₀ (by norm_num) h 4
    norm_num [hr4] at this
  constructor
  · refine ⟨by positivity, ⟨B.gen, H.integral⟩, ?_⟩
    change lengthSq B.gen = 8 * r
    apply Complex.ofReal_injective
    rw [← gram_self, Complex.ofReal_mul, Complex.ofReal_ofNat]
    apply gram_diag H
    intro φ
    apply (pow_left_inj₀ (by positivity) hr.le (by norm_num : 4 ≠ 0)).mp
    rw [← pow_mul, ← norm_pow, H.emb_pow, hr4]
    norm_num
  · rintro ⟨_, x, hx⟩
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (axis_span G x.property)
    change ∑ i, z i • axis D.gen i = (x : L) at hz
    rw [← hz, right_length G hr hr4] at hx
    have eq := mul_left_cancel₀ (by norm_num : (8:ℝ) ≠ 0) hx
    change (∑ i, twist 4 r i.val * (z i : ℝ)^2) = r at eq
    have hz0 (i : Fin 8) (hi : i ≠ 0) : z i = 0 := by
      by_contra hn
      have hh : (1:ℝ) ≤ (z i : ℝ)^2 := by
        exact_mod_cast (show (1:ℤ) ≤ z i ^ 2 by have := sq_pos_of_ne_zero hn; omega)
      have bound := Finset.single_le_sum (f := fun j ↦ twist 4 r j.val * (z j : ℝ)^2)
        (fun j _ ↦ mul_nonneg (twist_pos hr _ _).le (sq_nonneg _)) (Finset.mem_univ i)
      rw [eq] at bound
      exact (twist_gap h1 hr4 (show i.val ≠ 0 from fun e ↦ hi (Fin.ext e))).not_ge
        ((le_mul_of_one_le_right (twist_pos hr _ _).le hh).trans bound)
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hz0 j hj]) (by simp)] at eq
    simp [twist] at eq
    rw [← eq] at h1 h2
    have hl : (1:ℤ) < z 0 ^ 2 := by exact_mod_cast h1
    have hu : z 0 ^ 2 < (2:ℤ) := by exact_mod_cast h2
    omega

end ArithmeticJets.RadicalTheta

end
