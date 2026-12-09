-- ArithmeticJets/Interpolation/Newton.lean
module

public import ArithmeticJets
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Newton columns for arithmetic jets on arbitrary integer sites

At order m an input congruence modulo p^(m+k) forces an output congruence modulo p^k.
At a new site the sum of distances in valuation units measures the Newton product.
The largest truncated distance is already forced on any jet vanishing at the old sites.
Their difference is the available denominator. The key issue is to control differences
between two *unselected* sites after division.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset Polynomial UniqueFactorizationMonoid EuclideanDomain

variable {A B : Finset ℤ} {m p k : ℕ} {x y : ℤ}

/-- No base value is prescribed. Constants disappear in the polynomial quotient. -/
def CompatibleOn (m : ℕ) (A : Finset ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x ∈ A, ∀ y ∈ A, ∀ k : ℕ,
    (p : ℤ) ^ (m + k) ∣ x - y → (p : ℤ) ^ k ∣ f x - f y

/-- Every integral polynomial gives compatible values at every order. -/
theorem polynomial_compatible (m : ℕ) (A : Finset ℤ) (P : ℤ[X]) :
    CompatibleOn m A (fun x ↦ P.eval x) := by
  intro p _ x _ y _ k hd
  exact ((pow_dvd_pow (p : ℤ) (Nat.le_add_left k m)).trans hd).trans
    (Polynomial.sub_dvd_eval_sub x y P)

/-- Prime-power tests recover exactly the repository's signed radical quotient. -/
theorem core_iff (a b : ℤ) : divRadical a ∣ b ↔
    ∀ p : ℕ, p.Prime → ∀ k : ℕ, (p : ℤ) ^ (1 + k) ∣ a → (p : ℤ) ^ k ∣ b := by
  constructor
  · intro h p hp k hd
    apply dvd_trans _ h
    by_cases ha : a = 0
    · have h0 := radical_mul_divRadical (a := a)
      exact dvd_zero _ |>.trans (by
        rw [zero_dvd_iff]
        exact (mul_eq_zero.mp (h0.trans ha)).resolve_left radical_ne_zero)
    have hpi := Nat.prime_iff_prime_int.mp hp
    rw [pow_add, pow_one] at hd
    obtain ⟨r, hr⟩ := (dvd_radical_iff_of_irreducible hpi.irreducible ha).mpr
      ((dvd_mul_right _ _).trans hd)
    have hcop : IsCoprime (p : ℤ) r := by
      apply hpi.coprime_iff_not_dvd.mpr
      intro hd'
      exact hpi.not_isUnit (squarefree_radical (a := a) (p : ℤ) (by
        rw [hr]
        exact mul_dvd_mul_left _ hd'))
    have hmul := radical_mul_divRadical (a := a)
    rw [hr, mul_assoc] at hmul
    rw [← hmul, mul_dvd_mul_iff_left hpi.ne_zero] at hd
    exact (hcop.pow_left).dvd_of_dvd_mul_left hd
  · intro h
    rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hd
    rw [← Int.natCast_dvd, Nat.cast_pow] at hd ⊢
    rcases k with _ | k
    · simp
    apply h p hp
    rw [pow_add, pow_one]
    by_cases ha : a = 0
    · rw [ha]
      exact dvd_zero _
    have hpi := Nat.prime_iff_prime_int.mp hp
    have hr := (dvd_radical_iff_of_irreducible hpi.irreducible ha).mpr
      ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans (hd.trans (divRadical_dvd_self a)))
    exact (mul_dvd_mul hr hd).trans (dvd_of_eq radical_mul_divRadical)

theorem compatible_one (A : Finset ℤ) (f : ℤ → ℤ) :
    CompatibleOn 1 A f ↔ ∀ x ∈ A, ∀ y ∈ A, divRadical (x - y) ∣ f x - f y := by
  simp only [core_iff, CompatibleOn]
  exact ⟨fun h x hx y hy p hp ↦ h p hp x hx y hy, fun h p hp x hx y hy ↦ h x hx y hy p hp⟩

/-- The monic Newton polynomial attached to the sites already selected. -/
noncomputable def newton (B : Finset ℤ) : ℤ[X] := ∏ b ∈ B, (X - C b)

/-- A column before normalization. -/
def column (B : Finset ℤ) (x : ℤ) : ℤ := ∏ b ∈ B, (x - b)

theorem newton_eval (B : Finset ℤ) (x : ℤ) : (newton B).eval x = column B x := by
  simp [newton, column, Polynomial.eval_prod]

theorem column_zero (hx : x ∈ B) : column B x = 0 :=
  prod_eq_zero hx (sub_self x)

theorem column_ne (hx : x ∉ B) : column B x ≠ 0 :=
  prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr (by rintro rfl; exact hx hb)

theorem column_insert (hb : y ∉ B) (x : ℤ) :
    column (insert y B) x = (x - y) * column B x := by
  rw [column, prod_insert hb, column]

noncomputable section

/-- Valuation of a nonzero Newton value. -/
def weight (p : ℕ) (B : Finset ℤ) (x : ℤ) : ℕ := ∑ b ∈ B, padicValInt p (x - b)

/-- Valuation forced by agreement with zero on B. -/
def forced (p m : ℕ) (B : Finset ℤ) (x : ℤ) : ℕ :=
  B.sup fun b ↦ padicValInt p (x - b) - m

/-- The exponent of the next cyclic factor if x minimizes this cost. -/
def cost (p m : ℕ) (B : Finset ℤ) (x : ℤ) : ℕ := weight p B x - forced p m B x

theorem forced_le (p m : ℕ) (B : Finset ℤ) (x : ℤ) :
    forced p m B x ≤ weight p B x := by
  apply Finset.sup_le
  intro b hb
  exact (Nat.sub_le _ _).trans (single_le_sum (f := fun b ↦ padicValInt p (x - b))
    (fun _ _ ↦ Nat.zero_le _) hb)

theorem cost_add (p m : ℕ) (B : Finset ℤ) (x : ℤ) :
    cost p m B x + forced p m B x = weight p B x :=
  Nat.sub_add_cancel (forced_le p m B x)

theorem cost_insert (p m : ℕ) (hy : y ∉ B) (x : ℤ) :
    cost p m B x ≤ cost p m (insert y B) x := by
  simp only [cost, weight, forced, sum_insert hy, sup_insert]
  omega

theorem column_val [Fact p.Prime] (hx : x ∉ B) :
    padicValInt p (column B x) = weight p B x := by
  induction B using Finset.induction_on with
  | empty => simp [column, weight]
  | @insert b s hb ih =>
    rw [mem_insert, not_or] at hx
    rw [column_insert hb, padicValInt.mul (sub_ne_zero.mpr hx.1) (column_ne hx.2),
      ih hx.2, weight, weight, sum_insert hb]

theorem forced_dvd {f : ℤ → ℤ} (hf : CompatibleOn m A f) (hp : p.Prime)
    (hB : B ⊆ A) (hz : ∀ b ∈ B, f b = 0) (hx : x ∈ A) :
    (p : ℤ) ^ forced p m B x ∣ f x := by
  by_cases h : B.Nonempty
  · obtain ⟨b, hb, he⟩ := exists_mem_eq_sup B h (fun b ↦ padicValInt p (x - b) - m)
    rw [forced, he]
    by_cases hle : m ≤ padicValInt p (x - b)
    · have hd := hf p hp x hx b (hB hb) (padicValInt p (x - b) - m)
        (by rw [Nat.add_sub_of_le hle]; exact padicValInt_dvd _)
      rwa [hz b hb, sub_zero] at hd
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hle)]
  · simp [forced, not_nonempty_iff_eq_empty.mp h]

/-- A scaled product difference. All factors at x retain their valuation at y up to
the required precision. In the product rule the changed factor costs at most m + L. -/
theorem column_difference (p m j L : ℕ) (hxy : (p : ℤ) ^ (m + j) ∣ x - y)
    (hv : ∀ b ∈ B, padicValInt p (x - b) ≤ m + L) (hl : L ≤ j) :
    (p : ℤ) ^ (j + weight p B x) ∣
      (p : ℤ) ^ L * (column B x - column B y) := by
  induction B using Finset.induction_on with
  | empty => simp [column]
  | @insert b s hb ih =>
    have hvb := hv b (mem_insert_self _ _)
    have hys : (p : ℤ) ^ padicValInt p (x - b) ∣ y - b := by
      have hh := (pow_dvd_pow (p : ℤ) (show padicValInt p (x - b) ≤ m + j by omega)).trans hxy
      simpa only [sub_sub_sub_cancel_left] using dvd_sub (padicValInt_dvd (p := p) (x - b)) hh
    have hprod : (p : ℤ) ^ weight p s x ∣ column s x := by
      rw [weight, ← Finset.prod_pow_eq_pow_sum, column]
      exact prod_dvd_prod_of_dvd _ _ fun _ _ ↦ padicValInt_dvd _
    have h₁ := mul_dvd_mul (mul_dvd_mul (dvd_refl ((p : ℤ) ^ L)) hxy) hprod
    rw [← pow_add, ← pow_add] at h₁
    have h₂ := mul_dvd_mul hys (ih fun a ha ↦ hv a (mem_insert_of_mem ha))
    rw [← pow_add] at h₂
    rw [column_insert hb, column_insert hb, show weight p (insert b s) x =
      padicValInt p (x - b) + weight p s x by rw [weight, sum_insert hb, weight]]
    rw [show (p : ℤ) ^ L * ((x - b) * column s x - (y - b) * column s y) =
      (p : ℤ) ^ L * (x - y) * column s x +
      (y - b) * ((p : ℤ) ^ L * (column s x - column s y)) by ring]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans h₁) ((pow_dvd_pow _ (by omega)).trans h₂)

/-- If one endpoint has small Newton value in valuation units, use the product rule
at that endpoint. If both values vanish to the desired precision, subtract directly. -/
theorem column_congruence [hp : Fact p.Prime] {e : ℕ}
    (hmin : ∀ z ∈ A, z ∉ B → e ≤ cost p m B z) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : (p : ℤ) ^ (m + k) ∣ x - y) :
    (p : ℤ) ^ (e + k) ∣ column B x - column B y := by
  have aux (u v : ℤ) (hu : u ∈ A) (hd : (p : ℤ) ^ (m + k) ∣ u - v)
      (hs : ¬(p : ℤ) ^ (e + k) ∣ column B u) :
      (p : ℤ) ^ (e + k) ∣ column B u - column B v := by
    have hne : u ∉ B := fun h ↦ hs (by rw [column_zero h]; exact dvd_zero _)
    have hlt : weight p B u < e + k := by
      rw [← column_val (p := p) hne]
      exact lt_of_not_ge fun h ↦ hs ((pow_dvd_pow _ h).trans (padicValInt_dvd _))
    have hsum := cost_add p m B u
    have hle := hmin u hu hne
    have hv (b : ℤ) (hb : b ∈ B) : padicValInt p (u - b) ≤ m + forced p m B u := by
      have hh : padicValInt p (u - b) - m ≤ forced p m B u :=
        Finset.le_sup (f := fun b ↦ padicValInt p (u - b) - m) hb
      omega
    have hh := column_difference p m k (forced p m B u) hd hv (by omega)
    have hn : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.ne_zero
    rw [← mul_dvd_mul_iff_left (pow_ne_zero (forced p m B u) hn), ← pow_add]
    exact (pow_dvd_pow _ (by omega)).trans hh
  by_cases hu : (p : ℤ) ^ (e + k) ∣ column B x
  · by_cases hv : (p : ℤ) ^ (e + k) ∣ column B y
    · exact dvd_sub hu hv
    · exact dvd_sub_comm.mp (aux y x hy (dvd_sub_comm.mp hxy) hv)
  · exact aux x y hx hxy hu

/-- Greedy means minimizing the available denominator, not the full Newton valuation. -/
def Pivot (p m : ℕ) (A B : Finset ℤ) (x : ℤ) : Prop :=
  x ∈ A ∧ x ∉ B ∧ ∀ z ∈ A, z ∉ B → cost p m B x ≤ cost p m B z

theorem pivot_exists (p m : ℕ) (hne : (A \ B).Nonempty) :
    ∃ x, Pivot p m A B x := by
  obtain ⟨x, hx, h⟩ := exists_min_image (A \ B) (cost p m B) hne
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2,
    fun z hz hn ↦ h z (mem_sdiff.mpr ⟨hz, hn⟩)⟩

/-- A genuine integer column, with the denominator removed only on the specified sites. -/
def normalized (p e : ℕ) (B : Finset ℤ) (z : ℤ) : ℤ := column B z / (p : ℤ) ^ e

theorem scaled [Fact p.Prime] (h : Pivot p m A B x) (hy : y ∈ A) :
    (p : ℤ) ^ cost p m B x * normalized p (cost p m B x) B y = column B y := by
  apply Int.mul_ediv_cancel'
  by_cases hb : y ∈ B
  · rw [column_zero hb]
    exact dvd_zero _
  rw [padicValInt_dvd_iff, column_val hb]
  exact Or.inr ((h.2.2 y hy hb).trans (Nat.sub_le _ _))

theorem normalized_jet [hp : Fact p.Prime] (h : Pivot p m A B x) :
    CompatibleOn m A (normalized p (cost p m B x) B) := by
  intro q hq u hu v hv j hd
  let e := cost p m B x
  have he : (p : ℤ) ^ e * (normalized p e B u - normalized p e B v) =
      column B u - column B v := by
    rw [mul_sub, scaled h hu, scaled h hv]
  by_cases heq : p = q
  · subst q
    have hn := Int.natCast_ne_zero.mpr hp.out.ne_zero
    rw [← mul_dvd_mul_iff_left (pow_ne_zero e hn), he, ← pow_add]
    exact column_congruence h.2.2 hu hv hd
  · have hc : IsCoprime (q : ℤ) p :=
      ((Nat.coprime_primes hq hp.out).mpr (Ne.symm heq)).isCoprime
    apply (hc.pow (m := j) (n := e)).dvd_of_dvd_mul_left
    rw [he, ← newton_eval, ← newton_eval]
    exact ((pow_dvd_pow _ (Nat.le_add_left _ _)).trans hd).trans
      (Polynomial.sub_dvd_eval_sub _ _ _)

end

end ArithmeticJets.Interpolation
