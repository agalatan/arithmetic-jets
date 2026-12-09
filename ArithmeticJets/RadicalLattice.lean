-- ArithmeticJets/RadicalLattice.lean
module

public import ArithmeticJets.JacobiComparison

/-!
# Theta series of the two diagonal lattices

The second weight vector is obtained by rescaling the odd axes in opposite
directions in the two halves. All sums below include the zero vector.
-/

@[expose] public section
noncomputable section

namespace ArithmeticJets.RadicalTheta

open Real Finset

def gaussian {d : ℕ} (w : Fin d → ℝ) (z : Fin d → ℤ) :=
  exp (-π * ∑ j, w j * (z j : ℝ)^2)

lemma gaussian_hasSum {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    HasSum (gaussian w) (∏ i, theta (w i)) := by
  induction d with
  | zero =>
    simpa [gaussian] using (hasSum_fintype (gaussian w))
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv (fun _ : Fin (n+1) ↦ ℤ)).hasSum_iff]
    have h := ih (w := fun i ↦ w i.succ) (fun i ↦ hw _)
    have h0 := summable_term 0 (hw 0)
    convert h0.hasSum.mul h (h0.mul_of_nonneg h.summable
      (fun i ↦ by simp [term, (exp_pos _).le]) (fun i ↦ (exp_pos _).le)) using 1
    ext z
    simp only [Function.comp_apply, Fin.consEquiv_apply, gaussian, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, term, pow_zero, one_mul, mul_add, exp_add, mul_assoc]
    rfl

def twist (h : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then r^j else if j < h then 2 * r^j else r^j / 2

lemma twist_pos {r : ℝ} (hr : 0 < r) (h j : ℕ) : 0 < twist h r j := by
  unfold twist
  split_ifs <;> positivity

lemma product_strict {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hp : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  have gp (i) (hi : i ∈ s) := (hp i hi).trans_le (hle i hi)
  rw [← log_lt_log_iff (prod_pos hp) (prod_pos gp), log_prod (fun i hi ↦ (hp i hi).ne'),
    log_prod (fun i hi ↦ (gp i hi).ne')]
  obtain ⟨i, hi, h⟩ := hlt
  exact sum_lt_sum (fun j hj ↦ log_le_log (hp j hj) (hle j hj))
    ⟨i, hi, log_lt_log (hp i hi) h⟩

/-- The factor comparison for each of the paired axes. -/
lemma factor_pair {h j : ℕ} {t r : ℝ} (he : h % 2 = 0) (hj : j < h)
    (ht : 0 < t) (hr : 0 < r) (hm : 2 < r^h) :
    let a := theta (t * twist h r j) * theta (t * twist h r (h+j))
    let b := theta (t * r^j) * theta (t * r^(h+j))
    a ≤ b ∧ (j % 2 ≠ 0 → a < b) := by
  dsimp only
  have hpar : (h+j) % 2 = j % 2 := by omega
  by_cases hj2 : j % 2 = 0
  · simp [twist, hpar, hj2]
  have lt : 2 * (t * r^j) < t * r^(h+j) := by
    rw [pow_add]
    linarith only [mul_lt_mul_of_pos_right hm (by positivity : 0 < t * r^j)]
  have l := theta_pair (by positivity : 0 < t * r^j) (by norm_num : (1:ℝ) < 2) lt
  rw [show 2 * (t * r^j) = t * (2 * r^j) by ring, mul_div_assoc] at l
  simp only [twist, hpar, hj2, ite_false, ite_eq_left hj, ite_eq_right (by omega : ¬ h+j < h)]
  exact ⟨l.le, fun _ ↦ l⟩

/-- Strict comparison of the full infinite sums in dimension 2h, at every scale. -/
theorem radical_lattice_strict {h : ℕ} {t r : ℝ} (he : h % 2 = 0) (hh : 1 < h)
    (ht : 0 < t) (hr : 0 < r) (hm : 2 < r^h) :
    (∑' z : Fin (h+h) → ℤ, gaussian (fun i ↦ t * twist h r i.val) z) <
      ∑' z : Fin (h+h) → ℤ, gaussian (fun i ↦ t * r^i.val) z := by
  rw [(gaussian_hasSum (w := fun i : Fin (h+h) ↦ t * twist h r i.val)
      (fun i ↦ mul_pos ht (twist_pos hr _ _))).tsum_eq,
    (gaussian_hasSum (w := fun i : Fin (h+h) ↦ t * r^i.val)
      (fun i ↦ by positivity)).tsum_eq,
    Fin.prod_univ_add, Fin.prod_univ_add (fun i : Fin (h+h) ↦ theta (t * r^i.val)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine product_strict ?_ (fun i _ ↦ (factor_pair he i.isLt ht hr hm).1) ?_
  · intro i _
    exact mul_pos (moment_pos 0 (mul_pos ht (twist_pos hr _ _)))
      (moment_pos 0 (mul_pos ht (twist_pos hr _ _)))
  · exact ⟨⟨1, hh⟩, mem_univ _, (factor_pair he hh ht hr hm).2 (by norm_num)⟩

end ArithmeticJets.RadicalTheta

end
