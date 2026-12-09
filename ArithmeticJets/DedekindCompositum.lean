module

public import ArithmeticJets.DedekindEuler
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Splitting the compositum quotient

A proper intermediate compositum cuts a pair into two smaller pairs. Intersect
back with the first field before multiplying the two entire factors. This step
does not require the lattice of intermediate fields to be modular.
-/

@[expose] public section

namespace ArithmeticJets.DedekindCompositum

open NumberField IntermediateField Module

abbrev SubfieldQ := IntermediateField ℚ (AlgebraicClosure ℚ)

/-- A cut on the A side gives a compositum strictly between B and the full join. -/
def Cut (A B : SubfieldQ) : Prop :=
  ∃ C : SubfieldQ, A ⊓ B < C ∧ C ≤ A ∧ C ⊔ B < A ⊔ B

/-- Only use the value on number fields. This avoids dependent rewrites for equal fields. -/
noncomputable def zeta (A : SubfieldQ) : ℂ → ℂ := by
  classical
  exact if _ : NumberField A then dedekindZeta A else 0

theorem zeta_eq (A : SubfieldQ) [NumberField A] : zeta A = dedekindZeta A := by
  simp [zeta, ‹NumberField A›]

def Ratio (A B : SubfieldQ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
    g s * (zeta A s * zeta B s) = zeta (A ⊔ B) s * zeta (A ⊓ B) s

theorem ratio_comm {A B : SubfieldQ} (h : Ratio A B) : Ratio B A := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun s hs ↦ by rw [mul_comm (zeta B s), sup_comm, inf_comm, he s hs]⟩

theorem ratio_of_le {A B : SubfieldQ} (h : A ≤ B) : Ratio A B :=
  ⟨fun _ ↦ 1, differentiable_const 1, fun s _ ↦ by
    rw [one_mul, sup_eq_right.mpr h, inf_eq_left.mpr h, mul_comm]⟩

theorem finite_below {A B : SubfieldQ} [NumberField B] (h : A ≤ B) : NumberField A := by
  let : FiniteDimensional ℚ A :=
    FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion_injective h)
  exact ⟨⟩

theorem strict_degree {A B : SubfieldQ} [NumberField B] (h : A < B) :
    finrank ℚ A < finrank ℚ B :=
  lt_of_not_ge fun hle ↦ h.ne (eq_of_le_of_finrank_le h.le hle)

/-- The two intermediate zeta values cancel only in the half-plane of convergence. -/
theorem combine {A B T : SubfieldQ} [NumberField T] (hB : B ≤ T) (hT : T ≤ A ⊔ B)
    (hjoin : (A ⊓ T) ⊔ B = T) (h₁ : Ratio (A ⊓ T) B) (h₂ : Ratio A T) :
    Ratio A B := by
  let : NumberField ↥(A ⊓ T) := finite_below inf_le_right
  have hm : (A ⊓ T) ⊓ B = A ⊓ B := by rw [inf_assoc, inf_eq_right.mpr hB]
  have hj : A ⊔ T = A ⊔ B := le_antisymm (sup_le le_sup_left hT) (sup_le_sup_left hB _)
  obtain ⟨g, hg, eg⟩ := h₁
  obtain ⟨f, hf, ef⟩ := h₂
  refine ⟨fun s ↦ g s * f s, hg.mul hf, fun s hs ↦ ?_⟩
  have e₁ := eg s hs
  have e₂ := ef s hs
  rw [hjoin, hm] at e₁
  rw [hj] at e₂
  have hn (K : SubfieldQ) [NumberField K] : zeta K s ≠ 0 := by
    rw [zeta_eq]
    exact DedekindEuler.dedekind_ne_zero K hs
  apply mul_right_cancel₀ (mul_ne_zero (hn (A ⊓ T)) (hn T))
  calc
    _ = (g s * (zeta (A ⊓ T) s * zeta B s)) * (f s * (zeta A s * zeta T s)) := by ring
    _ = _ := by rw [e₁, e₂]; ring

/-- It suffices to test incomparable pairs with no cut on either side. -/
def Test : Prop :=
  ∀ (A B : SubfieldQ) [NumberField ↥(A ⊔ B)],
    ¬ A ≤ B → ¬ B ≤ A → ¬ Cut A B → ¬ Cut B A → Ratio A B

noncomputable def width (A B : SubfieldQ) : ℕ := finrank ℚ ↥(A ⊔ B) - finrank ℚ ↥(A ⊓ B)

theorem ratio_of_test (test : Test) (n : ℕ) :
    ∀ (A B : SubfieldQ) [NumberField ↥(A ⊔ B)], width A B < n → Ratio A B := by
  induction n with
  | zero => exact fun _ _ _ h ↦ False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    have step (A B : SubfieldQ) [NumberField ↥(A ⊔ B)] (hw : width A B < n + 1)
        (cut : Cut A B) : Ratio A B := by
      obtain ⟨C, hc, ha, ht⟩ := cut
      let T := C ⊔ B
      have hb : B ≤ T := le_sup_right
      have hu : A ⊓ B < A ⊓ T := hc.trans_le (le_inf ha le_sup_left)
      have hj : (A ⊓ T) ⊔ B = T :=
        le_antisymm (sup_le inf_le_right hb) (sup_le_sup_right (le_inf ha le_sup_left) B)
      have hm : (A ⊓ T) ⊓ B = A ⊓ B := by rw [inf_assoc, inf_eq_right.mpr hb]
      have he : A ⊔ T = A ⊔ B :=
        le_antisymm (sup_le le_sup_left ht.le) (sup_le_sup_left hb _)
      let : NumberField T := finite_below ht.le
      let : NumberField ↥(A ⊓ T) := finite_below (show A ⊓ T ≤ T from inf_le_right)
      have d₁ := strict_degree hu
      have d₂ : finrank ℚ T < finrank ℚ ↥(A ⊔ B) := strict_degree ht
      have d₃ := finrank_le_of_le_right (show A ⊓ T ≤ T from inf_le_right)
      unfold width at hw
      apply combine hb ht.le hj
      · have : NumberField ↥((A ⊓ T) ⊔ B) := by rw [hj]; infer_instance
        apply ih
        unfold width
        rw [hj, hm]
        omega
      · have : NumberField ↥(A ⊔ T) := by rw [he]; infer_instance
        apply ih
        unfold width
        rw [he]
        omega
    intro A B _ hw
    by_cases hab : A ≤ B
    · exact ratio_of_le hab
    by_cases hba : B ≤ A
    · exact ratio_comm (ratio_of_le hba)
    by_cases ha : Cut A B
    · exact step A B hw ha
    by_cases hb : Cut B A
    · have : NumberField ↥(B ⊔ A) := by rw [sup_comm]; infer_instance
      exact ratio_comm (step B A (by unfold width; rw [sup_comm, inf_comm]; exact hw) hb)
    exact test A B hab hba ha hb

/-- The original compositum assertion, with all four number field instances. -/
theorem compositum_iff_test :
    (∀ (A B : SubfieldQ) [NumberField A] [NumberField B]
      [NumberField ↥(A ⊔ B)] [NumberField ↥(A ⊓ B)],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta A s * dedekindZeta B s) =
          dedekindZeta ↥(A ⊔ B) s * dedekindZeta ↥(A ⊓ B) s) ↔ Test := by
  constructor
  · intro h A B _ _ _ _ _
    let : NumberField A := finite_below (show A ≤ A ⊔ B from le_sup_left)
    let : NumberField B := finite_below (show B ≤ A ⊔ B from le_sup_right)
    let : NumberField ↥(A ⊓ B) := finite_below (show A ⊓ B ≤ B from inf_le_right)
    unfold Ratio
    simp only [zeta_eq]
    exact h A B
  · intro test A B _ _ _ _
    have h := ratio_of_test test _ A B (Nat.lt_succ_self _)
    unfold Ratio at h
    simpa only [zeta_eq] using h

end ArithmeticJets.DedekindCompositum
