-- ArithmeticJets/SquareEndpoint.lean
module

public import ArithmeticJets.PrimorialRecurrence
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Finsupp.Encodable

/-!
# Sharpness at the square-period threshold

At index n, each prime with square at most n prescribes one residue.
The next four translates of the least CRT solution provide two disjoint
pairs of choices. Use one bit to select a pair and diagonalize inside it.
-/

@[expose] public section

namespace ArithmeticJets.SharpRigidity

open Finset Polynomial Filter Real Topology

noncomputable section

def band (n : ℕ) (b : Bool) (z : ℕ) : Prop :=
  if b then 3 * modulus n ≤ z ∧ z < 5 * modulus n
  else modulus n ≤ z ∧ z < 3 * modulus n

lemma extend_digit (n : ℕ) (a : (i : ℕ) → i < n → ℕ) (b : Bool) (v : ℚ) :
    ∃ z : ℕ, band n b z ∧ (z : ℚ) ≠ v ∧
      ∀ p : ℕ, p.Prime → ∀ i (hi : i < n), i + p^2 = n → z ≡ a i hi [MOD p] := by
  let S := (range (⌊√(n : ℝ)⌋₊+1)).filter Nat.Prime
  let r := fun p : ℕ ↦ if h : n-p^2 < n then a (n-p^2) h else 0
  have hn : ∀ p ∈ S, id p ≠ 0 := fun p hp ↦ (mem_filter.mp hp).2.ne_zero
  have pp : Set.Pairwise (↑S) (Function.onFun Nat.Coprime id) :=
    fun p hp q hq h ↦ (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h
  let y := Nat.chineseRemainderOfFinset r id S hn pp
  have hy : y.val < modulus n := Nat.chineseRemainderOfFinset_lt_prod r id hn pp
  let k : ℕ := if b then 3 else 1
  let u := y.val + k * modulus n
  have hm : 0 < modulus n := primorial_pos _
  obtain ⟨j, hj, he⟩ : ∃ j : ℕ, (j = k ∨ j = k+1) ∧
      ((y.val + j * modulus n : ℕ) : ℚ) ≠ v := by
    by_cases h : (u : ℚ) = v
    · refine ⟨k+1, Or.inr rfl, ?_⟩
      rw [← h]
      exact_mod_cast (show y.val + (k+1) * modulus n ≠ u by
        unfold u; rw [Nat.succ_mul]; omega)
    · exact ⟨k, Or.inl rfl, h⟩
  refine ⟨y.val + j * modulus n, ?_, he, ?_⟩
  · rcases hj with rfl | rfl <;> cases b <;> simp [band, k] <;> omega
  intro p hp i hi heq
  have hsq : (p : ℝ)^2 ≤ (n : ℝ) := by
    exact_mod_cast (show p^2 ≤ n by omega)
  have hmem : p ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le hsq))), hp⟩
  have hd : p ∣ modulus n := dvd_prod_of_mem (fun t ↦ t) hmem
  have hres : y.val ≡ r p [MOD p] := y.property p hmem
  have e : n-p^2 = i := by omega
  simp only [r, e, hi, dite_true] at hres
  simpa using hres.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd j))

theorem endpoint_sequence (b : ℕ → Bool) (v : ℕ → ℚ) :
    ∃ f : ℕ → ℕ, (∀ n, band n (b n) (f n)) ∧ (∀ n, (f n : ℚ) ≠ v n) ∧
      periodSq (fun n ↦ (f n : ℤ)) := by
  let step := fun (n : ℕ) (a : (i : ℕ) → i < n → ℕ) ↦
    (extend_digit n a (b n) (v n)).choose
  let f := fun n ↦ Nat.strongRecOn (motive := fun _ ↦ ℕ) n step
  have hs (n : ℕ) : band n (b n) (f n) ∧ (f n : ℚ) ≠ v n ∧
      ∀ p : ℕ, p.Prime → ∀ i, i < n → i + p^2 = n → f n ≡ f i [MOD p] := by
    have eq : f n = step n (fun i _ ↦ f i) := Nat.strongRecOn_eq step n
    rw [eq]
    exact (extend_digit n (fun i _ ↦ f i) (b n) (v n)).choose_spec
  refine ⟨f, fun n ↦ (hs n).1, fun n ↦ (hs n).2.1, ?_⟩
  intro p hp n
  have hpos := pow_pos hp.pos 2
  exact Nat.modEq_iff_dvd.mp ((hs _).2.2 p hp n (by omega) rfl).symm

lemma endpoint_limit {f : ℕ → ℕ} {b : ℕ → Bool} (hb : ∀ n, band n (b n) (f n)) :
    Tendsto (fun n ↦ log (1 + |(f n : ℝ)|) / √(n : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ ↦ log (modulus n) / √(n : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Chebyshev.theta_eq_log_primorial, modulus] using
      (Chebyshev.tendsto_theta_div_atTop.comp
        (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hz : Tendsto (fun n : ℕ ↦ log 5 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu := hz.add ht
  rw [zero_add] at hu
  have bound (n : ℕ) : (modulus n : ℝ) ≤ 1 + |(f n : ℝ)| ∧
      1 + |(f n : ℝ)| ≤ 5 * (modulus n : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h := hb n
    unfold band at h
    exact_mod_cast (show modulus n ≤ 1 + f n ∧ 1 + f n ≤ 5 * modulus n by split at h <;> omega)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu
  · intro n
    exact div_le_div_of_nonneg_right
      (log_le_log (by exact_mod_cast primorial_pos _) (bound n).1) (sqrt_nonneg _)
  · intro n
    dsimp only
    rw [← add_div, ← log_mul (by norm_num) (by exact_mod_cast (primorial_pos _).ne')]
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (bound n).2) (sqrt_nonneg _)

/-- Continuum many nonpolynomial sequences with a genuine limit of one. -/
theorem square_endpoint :
    ∃ F : (ℕ → Bool) → ℕ → ℤ, Function.Injective F ∧ ∀ b,
      periodSq (F b) ∧
      (¬ ∃ P : ℚ[X], ∀ n : ℕ, (F b n : ℚ) = P.eval (n : ℚ)) ∧
      Tendsto (fun n ↦ log (1 + |(F b n : ℝ)|) / √(n : ℝ)) atTop (𝓝 1) := by
  let : Countable ℚ[X] := Function.Injective.countable
    (show Function.Injective (AddMonoidAlgebra.coeff : ℚ[X] → ℕ →₀ ℚ) from
      AddMonoidAlgebra.coeff_injective)
  obtain ⟨P, hp⟩ := exists_surjective_nat ℚ[X]
  choose G hg using fun b ↦ endpoint_sequence b (fun n ↦ (P n).eval n)
  refine ⟨fun b n ↦ G b n, ?_, fun b ↦ ⟨(hg b).2.2, ?_, ?_⟩⟩
  · intro b c he
    funext n
    have eq : G b n = G c n := Int.ofNat_inj.mp (congrFun he n)
    have h := (hg b).1 n
    have k := (hg c).1 n
    rw [eq] at h
    cases hb : b n <;> cases hc : c n <;> simp [band, hb, hc] at h k ⊢ <;> omega
  · rintro ⟨Q, hq⟩
    obtain ⟨n, rfl⟩ := hp Q
    exact (hg b).2.1 n (by simpa using hq n)
  · simpa only [Int.cast_natCast] using endpoint_limit (hg b).1

end

end ArithmeticJets.SharpRigidity
