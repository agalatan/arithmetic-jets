-- ArithmeticJets/SkolemRank.lean
module

public import ArithmeticJets.SkolemWave
public import ArithmeticJets.SkolemDimension

/-! # Exact shift rank and detection from a finite window -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem
open Polynomial Module

/-- Each wave contributes at most one generator per degree, counting the constant term.
The construction allows repeated frequencies and empty support. -/
theorem span_upper {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (hb : ∀ i, β i ≠ 0) (hp : ∀ i, Q i ≠ 0) :
    ∃ V : Submodule ℂ SeqC, (∑ i, wave (β i) (Q i)) ∈ V ∧ FiniteDimensional ℂ V ∧
      Module.finrank ℂ V ≤ ∑ i, ((Q i).natDegree + 1) ∧ (∀ x ∈ V, shift x ∈ V) := by
  let D (i : Fin s) := shift - β i • (1 : End ℂ SeqC)
  let v (i : Fin s) (k : ℕ) := (D i ^ k) (wave (β i) (Q i))
  let g : (Σ i : Fin s, Fin ((Q i).natDegree + 1)) → SeqC := fun a ↦ v a.1 a.2.val
  let V := Submodule.span ℂ (Set.range g)
  have gen (i : Fin s) (k : ℕ) (hk : k < (Q i).natDegree + 1) : v i k ∈ V :=
    Submodule.subset_span ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩
  refine ⟨V, ?_, Module.Finite.span_of_finite ℂ (Set.finite_range g), ?_, ?_⟩
  · exact V.sum_mem fun i _ ↦ by simpa [v] using gen i 0 (Nat.succ_pos _)
  · exact (finrank_range_le_card (R := ℂ) g).trans (by simp [Fintype.card_sigma])
  · suffices h : V ≤ V.comap shift from fun _ hx ↦ h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, ⟨k, hk⟩⟩, rfl⟩
    change shift (v i k) ∈ V
    have next : v i (k + 1) ∈ V := by
      by_cases h : k + 1 < (Q i).natDegree + 1
      · exact gen i _ h
      · rw [show k + 1 = (Q i).natDegree + 1 by omega]
        rw [show v i ((Q i).natDegree + 1) = 0 from (wave_order (hb i) (hp i)).1]
        exact V.zero_mem
    have step : v i (k + 1) = shift (v i k) - β i • v i k := by
      simp only [v, pow_succ', mul_apply_eq_comp, D, LinearMap.sub_apply,
        LinearMap.smul_apply, one_apply_eq_self]
    rw [step] at next
    exact (V.sub_mem_iff_left (V.smul_mem (β i) (gen i k hk))).mp next

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem
open Polynomial Module

/-- Span of all columns of the infinite Hankel matrix of `x`. -/
def shiftSpan (x : SeqC) : Submodule ℂ SeqC :=
  Submodule.span ℂ (Set.range fun j : ℕ ↦ (shift ^ j) x)

theorem mem_shiftSpan (x : SeqC) : x ∈ shiftSpan x :=
  Submodule.subset_span ⟨0, by simp⟩

theorem shiftSpan_stable (x : SeqC) : ∀ y ∈ shiftSpan x, shift y ∈ shiftSpan x := by
  suffices h : shiftSpan x ≤ (shiftSpan x).comap shift from fun _ hy ↦ h hy
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span ⟨j + 1, by simp only [pow_succ', mul_apply_eq_comp]⟩

theorem shiftSpan_le {V : Submodule ℂ SeqC} {x : SeqC} (hx : x ∈ V)
    (hv : ∀ y ∈ V, shift y ∈ V) : shiftSpan x ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  induction j with
  | zero => simpa using hx
  | succ j ih => simp only [pow_succ', mul_apply_eq_comp]; exact hv _ ih

/-- The order after cancellation is the rank of the actual sequence. -/
theorem shiftSpan_rank {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (hinj : Function.Injective β) (hb : ∀ i, β i ≠ 0) (hp : ∀ i, Q i ≠ 0)
    {x : SeqC} (he : x = ∑ i, wave (β i) (Q i)) :
    FiniteDimensional ℂ (shiftSpan x) ∧
      finrank ℂ (shiftSpan x) = ∑ i, ((Q i).natDegree + 1) := by
  obtain ⟨V, hx, hfd, hk, hv⟩ := span_upper β Q hb hp
  rw [← he] at hx
  have hle := shiftSpan_le hx hv
  have hfin := Submodule.finiteDimensional_of_le hle
  refine ⟨hfin, le_antisymm ((Submodule.finrank_mono hle).trans hk) ?_⟩
  have hw (i : Fin s) : wave (β i) (Q i) ∈ shift.maxGenEigenspace (β i) :=
    (shift.mem_maxGenEigenspace _ _).mpr ⟨_, (wave_order (hb i) (hp i)).1⟩
  have hsum : ∑ i, wave (β i) (Q i) ∈ shiftSpan x := he ▸ mem_shiftSpan x
  exact total_cost _ (shiftSpan_stable x) β Q hinj hb hp
    (separate _ (shiftSpan_stable x) β hinj _ hw hsum)

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem

open Module

/-- A sequence in a shift-invariant space of dimension `d` is determined by its first
`d` terms. The shift need not be invertible. -/
theorem zero_of_initial_window (V : Submodule ℂ SeqC) [FiniteDimensional ℂ V]
    (hv : ∀ x ∈ V, shift x ∈ V) (x : SeqC) (hx : x ∈ V)
    (hz : ∀ n : ℕ, n < finrank ℂ V → x n = 0) : x = 0 := by
  classical
  by_contra hne
  have hex : ∃ n, x n ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let m := Nat.find hex
  have hm : x m ≠ 0 := Nat.find_spec hex
  have hm0 (n : ℕ) (h : n < m) : x n = 0 := not_not.mp (Nat.find_min hex h)
  have hbound : finrank ℂ V ≤ m := le_of_not_gt fun h ↦ hm (hz m h)
  let Z (i : ℕ) : Submodule ℂ SeqC :=
    { carrier := {f | f ∈ V ∧ ∀ n : ℕ, n < i → f n = 0}
      zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
      add_mem' := by
        rintro y z ⟨hy, hy0⟩ ⟨hz', hz0⟩
        exact ⟨V.add_mem hy hz', fun n hn ↦ by simp [hy0 n hn, hz0 n hn]⟩
      smul_mem' := by
        rintro a y ⟨hy, hy0⟩
        exact ⟨V.smul_mem a hy, fun n hn ↦ by simp [hy0 n hn]⟩ }
  have hle (i : ℕ) : Z i ≤ V := fun _ h ↦ h.1
  have htail (t : ℕ) : (fun n ↦ x (n + t)) ∈ V := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      have h := hv _ ih
      change (fun n ↦ x (n + 1 + t)) ∈ V at h
      simpa only [Nat.add_right_comm _ 1, Nat.add_assoc] using h
  have hd (i : ℕ) (hi : i ≤ m) : finrank ℂ (Z (i + 1)) < finrank ℂ (Z i) := by
    have := Submodule.finiteDimensional_of_le (hle i)
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (fun y hy ↦ ⟨hy.1, fun n hn ↦ hy.2 n (by omega)⟩) ?_
    intro ge
    have hw : (fun n ↦ x (n + (m - i))) ∈ Z i := ⟨htail _, fun n hn ↦ hm0 _ (by omega)⟩
    have h0 := (ge hw).2 i (by omega)
    change x (i + (m - i)) = 0 at h0
    rw [show i + (m - i) = m by omega] at h0
    exact hm h0
  have drop (i : ℕ) (hi : i ≤ m + 1) : finrank ℂ (Z i) + i ≤ finrank ℂ V := by
    induction i with
    | zero => simpa only [Nat.add_zero] using Submodule.finrank_mono (hle 0)
    | succ i ih =>
      have low := hd i (by omega)
      have prev := ih (by omega)
      omega
  have := drop (m + 1) le_rfl
  omega

end ArithmeticJets.Skolem
