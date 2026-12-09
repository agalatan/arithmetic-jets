-- ArithmeticJets/PrimorialRecurrence.lean
module

public import ArithmeticJets.ShiftContraction
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.EReal.Basic

/-!
# A polynomial recurrence from a collision modulo a primorial

For the first N indices use one fixed modulus. Beyond N the primes up to the
square root of the current index divide the residual by strong induction.
-/

@[expose] public section

namespace ArithmeticJets.SharpRigidity

open Finset Polynomial HankelRigidity FiniteRigidityBootstrap Filter Real

noncomputable section

def modulus (n : ℕ) := primorial ⌊√(n : ℝ)⌋₊

def periodSq (f : ℕ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p ^ 2) - f n)

lemma horner_period {f : ℕ → ℤ} (hf : periodSq f) (P : ℕ → ℤ[X]) (D : ℕ) :
    periodSq (horner P f D) := by
  intro p hp n
  have he (j : ℕ) : (f (n + p^2 + j) : ZMod p) = (f (n+j) : ZMod p) := by
    rw [add_right_comm, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact hf p hp _
  induction D with
  | zero => simp [horner]
  | succ d ih =>
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at ih ⊢
    have hs : ((shiftEval (P d) f (n+p^2) : ℤ) : ZMod p) =
        ((shiftEval (P d) f n : ℤ) : ZMod p) := by
      simp only [shiftEval, Polynomial.sum, Int.cast_sum, Int.cast_mul, he]
    simp only [horner]
    push_cast
    rw [hs, ih]
    simp

lemma lift_prefix {g : ℕ → ℤ} (hg : periodSq g) {N : ℕ}
    (init : ∀ n < N, (modulus N : ℤ) ∣ g n)
    (bound : ∀ n, |(g n : ℝ)| < (modulus (max N n) : ℝ)) :
    ∀ n, g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd : (modulus (max N n) : ℤ) ∣ g n := by
      rcases lt_or_ge n N with hn | hn
      · rw [max_eq_left hn.le]; exact init n hn
      rw [max_eq_right hn, Int.natCast_dvd]
      unfold modulus primorial
      apply prod_primes_dvd
      · exact fun p hp ↦ Nat.prime_iff.mp (mem_filter.mp hp).2
      intro p hp
      obtain ⟨hl, hp'⟩ := mem_filter.mp hp
      have hpr : (p : ℝ) ≤ √(n : ℝ) := le_trans
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hl))) (Nat.floor_le (by positivity))
      have hsq : p^2 ≤ n := by
        have hreal : (p : ℝ)^2 ≤ (n : ℝ) :=
          (pow_le_pow_left₀ (by positivity) hpr 2).trans_eq (sq_sqrt (by positivity))
        exact_mod_cast hreal
      have hpos := pow_pos hp'.pos 2
      have he := hg p hp' (n - p^2)
      rw [Nat.sub_add_cancel hsq, ih (n - p^2) (by omega), sub_zero] at he
      exact Int.natCast_dvd.mp he
    have hh : |g n| < (modulus (max N n) : ℤ) := by exact_mod_cast bound n
    rw [← Int.natCast_natAbs] at hh
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using Nat.cast_lt.mp hh)

def row {L A : ℕ} (u : Fin (L+1) → Fin (A+1)) : ℤ[X] :=
  ∑ j : Fin (L+1), monomial (j : ℕ) ((u j : ℕ) : ℤ)

lemma row_diff {L A : ℕ} (u v : Fin (L+1) → Fin (A+1)) :
    row u - row v = boxDiffPoly u v := by
  simp only [row, boxDiffPoly, map_sub, sum_sub_distrib]

lemma horner_sub (P B : ℕ → ℤ[X]) (f : ℕ → ℤ) (d n : ℕ) :
    horner (P - B) f d n = horner P f d n - horner B f d n := by
  induction d with
  | zero => simp [horner]
  | succ d ih =>
    simp only [horner, ih, Pi.sub_apply, shiftEval_sub]
    ring

theorem box_collision (f : ℕ → ℤ) (L D A N : ℕ)
    (hc : modulus N ^ N < ((A+1) ^ (L+1)) ^ D) :
    ∃ P : ℕ → ℤ[X], (∃ i < D, P i ≠ 0) ∧
      (∀ i < D, (P i).natDegree ≤ L ∧ weight (P i) ≤ (L+1)*A) ∧
      ∀ n < N, (modulus N : ℤ) ∣ horner P f D n := by
  classical
  let V := Fin D → Fin (L+1) → Fin (A+1)
  let F : V → ℕ → ℤ[X] := fun u i ↦ if h : i < D then row (u ⟨i,h⟩) else 0
  let : NeZero (modulus N) := ⟨(primorial_pos _).ne'⟩
  let φ : V → Fin N → ZMod (modulus N) := fun u n ↦ horner (F u) f D n
  have hh : Fintype.card (Fin N → ZMod (modulus N)) < Fintype.card V := by
    simpa only [V, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hc
  obtain ⟨u, v, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hh
  refine ⟨F u - F v, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, i.isLt, ?_⟩
    simp only [Pi.sub_apply, F, i.isLt, dite_true, Fin.eta, row_diff]
    exact (boxDiffPoly_props hi).1
  · intro i hi
    simp only [Pi.sub_apply, F, hi, dite_true]
    by_cases eq : u ⟨i,hi⟩ = v ⟨i,hi⟩
    · simp [eq, weight]
    rw [row_diff]
    obtain ⟨_, hd, hb, _⟩ := boxDiffPoly_props eq
    refine ⟨hd, ?_⟩
    rw [← Nat.cast_le (α := ℤ)]
    simpa only [weight, Nat.cast_sum, Int.natCast_natAbs] using hb
  · intro n hn
    rw [horner_sub, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact congrFun he.symm ⟨n, hn⟩

lemma horner_size {P : ℕ → ℤ[X]} {f : ℕ → ℤ} {D L W x n : ℕ} {H : ℝ}
    (hp : ∀ i < D, (P i).natDegree ≤ L ∧ weight (P i) ≤ W)
    (hf : ∀ i ≤ L, |(f (n+i) : ℝ)| ≤ H) (hH : 0 ≤ H) (hn : n ≤ x) (hx : 2 ≤ x) :
    |(horner P f D n : ℝ)| ≤ (x : ℝ) ^ (2*D) * (W * H) := by
  induction D with
  | zero => simp only [horner, Int.cast_zero, abs_zero]; positivity
  | succ d ih =>
    have hb := ih (fun i hi ↦ hp i (by omega))
    obtain ⟨hd, hw⟩ := hp d (by omega)
    have ht : |((shiftEval (P d) f n : ℤ) : ℝ)| ≤ W * H := by
      unfold shiftEval Polynomial.sum
      rw [Int.cast_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hH)
      rw [weight, Nat.cast_sum, sum_mul]
      refine sum_le_sum fun i hi ↦ ?_
      rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (hf i ((le_natDegree_of_mem_supp i hi).trans hd))
        (by positivity)
    rw [horner, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have h1 : (1 : ℝ) ≤ (x : ℝ)^(2*d) := one_le_pow₀ (by linarith)
    calc
      _ ≤ (x : ℝ) * (x ^ (2*d) * ((W : ℝ) * H)) + x ^ (2*d) * ((W : ℝ) * H) := by
        exact add_le_add (mul_le_mul (Nat.cast_le.mpr hn) hb (abs_nonneg _) (by positivity))
          (ht.trans (le_mul_of_one_le_left (by positivity) h1))
      _ = ((x : ℝ)+1) * (x ^ (2*d) * ((W : ℝ) * H)) := by ring
      _ ≤ (x : ℝ)^2 * (x ^ (2*d) * ((W : ℝ) * H)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

lemma sqrt_large (B : ℝ) : ∀ᶠ n : ℕ in atTop, B < √(n : ℝ) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop B)

lemma modulus_bounds {a : ℝ} (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, exp (a * √(n : ℝ)) < (modulus n : ℝ) ∧
      (modulus n : ℝ) < exp (2 * √(n : ℝ)) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_const_lt ha, ht.eventually_lt_const (by norm_num : (1:ℝ) < 2),
    sqrt_large 0] with n hl hu hn
  change a < Chebyshev.theta (√(n : ℝ)) / √(n : ℝ) at hl
  change Chebyshev.theta (√(n : ℝ)) / √(n : ℝ) < 2 at hu
  rw [Chebyshev.theta_eq_log_primorial, lt_div_iff₀ hn] at hl
  rw [Chebyshev.theta_eq_log_primorial, div_lt_iff₀ hn] at hu
  have hp : (0 : ℝ) < modulus n := by exact_mod_cast primorial_pos _
  exact ⟨(lt_log_iff_exp_lt hp).mp hl, (log_lt_iff_lt_exp hp).mp hu⟩

lemma absorb_power (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^d ≤ exp (δ * √(n : ℝ)) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (show 0 < δ / (d+1) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, eventually_ge_atTop 1] with n hn h
  have hp : (0 : ℝ) < n := by exact_mod_cast h
  simp only [Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hn
  rw [← log_le_iff_le_exp (by positivity), log_pow]
  nlinarith [Real.log_natCast_nonneg n]

lemma uniform_growth {f : ℕ → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ᶠ n : ℕ in atTop, log (1 + |(f n : ℝ)|) ≤ c * √(n : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |(f n : ℝ)| ≤ exp (B + c * √(n : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  let b := fun n ↦ log (1 + |(f n : ℝ)|)
  have hn (n : ℕ) : 0 ≤ b n := log_nonneg (by simp)
  have hB := sum_nonneg (s := range N) (fun n _ ↦ hn n)
  refine ⟨∑ n ∈ range N, b n, hB, fun n ↦ ?_⟩
  apply le_trans (show |(f n : ℝ)| ≤ 1 + |(f n : ℝ)| by linarith)
  rw [← log_le_iff_le_exp (by positivity)]
  rcases lt_or_ge n N with h | h
  · exact (single_le_sum (f := b) (fun i _ ↦ hn i) (mem_range.mpr h)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (hN n h).trans (le_add_of_nonneg_left hB)

lemma linear_windows {f : ℕ → ℤ} {B c : ℝ} (hc : c ≤ 1)
    (hg : ∀ n : ℕ, |(f n : ℝ)| ≤ exp (B + c * √(n : ℝ))) (L : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n ≤ L * m, |f n| < 2 ^ m := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  apply eventually_atTop.1
  filter_upwards [sqrt_large 1, sqrt_large ((|B| + √(L : ℝ)) / log 2)] with m h hm
  intro n hn
  rw [div_lt_iff₀ hp] at hm
  have hl := mul_lt_mul_of_pos_right hm (by linarith : 0 < √(m : ℝ))
  have hs : √(n : ℝ) ≤ √(L : ℝ) * √(m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have he : B + c * √(n : ℝ) < (m : ℝ) * log 2 := by
    nlinarith only [hl, hs, mul_le_mul_of_nonneg_right hc (sqrt_nonneg (n : ℝ)),
      le_abs_self B, mul_le_mul_of_nonneg_left h.le (abs_nonneg B),
      congrArg (· * log 2) (sq_sqrt (Nat.cast_nonneg (α := ℝ) m))]
  have hh := (hg n).trans_lt (exp_lt_exp.mpr he)
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)] at hh
  exact_mod_cast hh

lemma shifted_growth {f : ℕ → ℤ} {B c δ : ℝ} (hδ : 0 < δ)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hg : ∀ n : ℕ, |(f n : ℝ)| ≤ exp (B + c * √(n : ℝ)))
    {K x n i : ℕ} (hk : 2 < (K : ℝ) * δ) (hx : B ≤ δ * √(x : ℝ))
    (hn : n ≤ x) (hi : K * i ≤ x) :
    |(f (n+i) : ℝ)| ≤ exp ((c+2*δ) * √(x : ℝ)) := by
  have hi' : (i : ℝ) ≤ δ * x := by
    have hi'' : (K : ℝ) * i ≤ x := by exact_mod_cast hi
    nlinarith only [mul_le_mul_of_nonneg_left hi'' hδ.le,
      mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg i), Nat.cast_nonneg (α := ℝ) i]
  have hs : √((n+i : ℕ) : ℝ) ≤ (1+δ) * √(x : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity), Nat.cast_add]
    nlinarith only [hi', (show (n : ℝ) ≤ x by exact_mod_cast hn), mul_nonneg (sq_nonneg δ)
      (Nat.cast_nonneg (α := ℝ) x), mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) x)]
  apply (hg _).trans
  rw [exp_le_exp]
  nlinarith only [hx, mul_le_mul_of_nonneg_left hs hc,
    mul_le_mul_of_nonneg_right hc' (mul_nonneg hδ.le (sqrt_nonneg (x : ℝ)))]

lemma box_volume {K L N A : ℕ} {δ : ℝ} (hk : 2 < (K : ℝ) * δ)
    (hn : N = K * (L+1)) (hN : 0 < N)
    (hu : (modulus N : ℝ) < exp (2 * √(N : ℝ)))
    (ha : exp (δ * √(N : ℝ)) < (A : ℝ) + 1) :
    modulus N ^ N < ((A+1) ^ (L+1)) ^ (K*K) := by
  have hstep : modulus N < (A+1)^K := by
    have h : (modulus N : ℝ) < ((A : ℝ)+1)^K := by
      calc
        _ < exp (2 * √(N : ℝ)) := hu
        _ < exp (K * (δ * √(N : ℝ))) := by
          rw [← mul_assoc, exp_lt_exp]
          exact mul_lt_mul_of_pos_right hk (by positivity)
        _ ≤ _ := by rw [exp_nat_mul]; gcongr
    exact_mod_cast h
  have he : (L+1) * (K*K) = K * N := by rw [hn]; ring
  rw [← pow_mul, he, pow_mul]
  exact Nat.pow_lt_pow_left hstep hN.ne'

lemma residual_bound {P : ℕ → ℤ[X]} {f : ℕ → ℤ} {B c δ : ℝ}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hg : ∀ n : ℕ, |(f n : ℝ)| ≤ exp (B + c * √(n : ℝ)))
    {K L D A x n : ℕ} (hk : 2 < (K : ℝ) * δ)
    (hp : ∀ i < D, (P i).natDegree ≤ L ∧ weight (P i) ≤ (L+1)*A)
    (hx : B ≤ δ * √(x : ℝ)) (hn : n ≤ x) (hi : K * (L+1) ≤ x)
    (hxl : 2 ≤ x) (ha : (A : ℝ) ≤ exp (δ * √(x : ℝ)))
    (hpow : (x : ℝ)^(2*D+1) ≤ exp (δ * √(x : ℝ)))
    (hm : exp ((c+4*δ) * √(x : ℝ)) < (modulus x : ℝ)) :
    |(horner P f D n : ℝ)| < (modulus x : ℝ) := by
  have hk' : 0 < K := Nat.pos_of_ne_zero (by intro eq; norm_num [eq] at hk)
  have hl : L+1 ≤ x := (Nat.le_mul_of_pos_left _ hk').trans hi
  have hf := fun i (h : i ≤ L) ↦ shifted_growth hδ hc hc' hg hk hx hn
    ((Nat.mul_le_mul_left K (Nat.le_succ_of_le h)).trans hi)
  apply lt_of_le_of_lt (horner_size hp hf (by positivity) hn hxl)
  apply lt_of_le_of_lt _ hm
  rw [Nat.cast_mul]
  calc
    _ ≤ (x : ℝ)^(2*D) * (x * exp (δ * √(x : ℝ)) * exp ((c+2*δ)*√(x : ℝ))) := by
      gcongr
    _ = (x : ℝ)^(2*D+1) * exp (δ * √(x : ℝ)) * exp ((c+2*δ)*√(x : ℝ)) := by
      rw [pow_succ]; ring
    _ ≤ exp (δ * √(x : ℝ)) * exp (δ * √(x : ℝ)) * exp ((c+2*δ)*√(x : ℝ)) := by
      gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring

theorem polynomial_recurrence {f : ℕ → ℤ} {c B : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hf : periodSq f) (hg : ∀ n : ℕ, |(f n : ℝ)| ≤ exp (B + c * √(n : ℝ))) :
    ∃ (D : ℕ) (P : ℕ → ℤ[X]), (∃ i < D, P i ≠ 0) ∧ ∀ n, horner P f D n = 0 := by
  let δ := (1-c)/5
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨K, hk⟩ := exists_nat_gt (2 / δ)
  rw [div_lt_iff₀ hd] at hk
  have hk' : 0 < K := Nat.pos_of_ne_zero (by intro eq; norm_num [eq] at hk)
  let D := K*K
  have he := (modulus_bounds (show c+4*δ < 1 by unfold δ; linarith)).and
    ((absorb_power (2*D+1) hd).and ((sqrt_large (B/δ)).and (eventually_ge_atTop 2)))
  obtain ⟨L, hL⟩ := eventually_atTop.1 he
  let N := K*(L+1)
  have hn : L ≤ N := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hk')
  let A := ⌊exp (δ * √(N : ℝ))⌋₊
  have hcard := box_volume hk rfl (show 0 < N by unfold N; positivity)
    (hL N hn).1.2 (Nat.lt_floor_add_one _)
  obtain ⟨P, hne, hp, init⟩ := box_collision f L D A N hcard
  refine ⟨D, P, hne, lift_prefix (horner_period hf P D) init ?_⟩
  intro n
  let x := max N n
  have hnx : N ≤ x := le_max_left _ _
  obtain ⟨⟨hm, _⟩, hpow, hb, hx⟩ := hL x (hn.trans hnx)
  rw [div_lt_iff₀ hd, mul_comm] at hb
  have ha : (A : ℝ) ≤ exp (δ * √(x : ℝ)) := by
    apply (Nat.floor_le (by positivity : 0 ≤ exp (δ * √(N : ℝ)))).trans
    gcongr
  exact residual_bound hd hc hc'.le hg hk hp hb.le (le_max_right _ _) hnx hx ha hpow hm

/-- Sharp global rigidity at every fixed logarithmic growth constant below one. -/
theorem sharp_square_rigidity (f : ℕ → ℤ)
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p ^ 2) - f n))
    {c : ℝ} (hc : c < 1)
    (hg : ∀ᶠ n : ℕ in atTop, log (1 + |(f n : ℝ)|) ≤ c * √(n : ℝ)) :
    ∃ P : ℚ[X], ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
  have hc' : max c 0 < 1 := max_lt hc zero_lt_one
  have hg' : ∀ᶠ n : ℕ in atTop, log (1 + |(f n : ℝ)|) ≤ max c 0 * √(n : ℝ) :=
    hg.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  obtain ⟨B, _, hB⟩ := uniform_growth (le_max_right _ _) hg'
  obtain ⟨D, P, hne, hend⟩ := polynomial_recurrence (le_max_right _ _) hc' hper hB
  obtain ⟨Q, hq, hrec⟩ := fixed_recurrence hne hend (linear_windows hc'.le hB)
  exact polynomial_of_recurrence hper hq hrec

/-- The extended real limsup avoids any boundedness assumption on the ratios. -/
theorem square_limsup_rigidity (f : ℕ → ℤ)
    (hper : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ (f (n + p ^ 2) - f n))
    (hg : limsup (fun n : ℕ ↦ ((log (1 + |(f n : ℝ)|) / √(n : ℝ) : ℝ) : EReal))
      atTop < 1) :
    ∃ P : ℚ[X], ∀ n : ℕ, (f n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨c, h, hc⟩ := EReal.exists_between_coe_real hg
  refine sharp_square_rigidity f hper (c := c) (by exact_mod_cast hc) ?_
  filter_upwards [eventually_lt_of_limsup_lt h, sqrt_large 0] with n hn hp
  exact ((div_lt_iff₀ hp).mp (EReal.coe_lt_coe_iff.mp hn)).le

end

end ArithmeticJets.SharpRigidity
