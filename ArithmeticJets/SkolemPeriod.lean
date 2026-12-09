module

public import ArithmeticJets.ExplicitBounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Nat.Find
public import Mathlib.RingTheory.FiniteType

/-!
# From a periodic zero set to a first-zero bound

A positive period and a cutoff usually give a search through one more period. For a linear
recurrence, a tail of zeros along a progression extends back one step whenever the preceding
index is at least the dimension times the period. Thus the cutoff itself suffices for the
explicit Skolem bound, conditional on the corresponding periodicity statement.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

/-- The state transition with the coefficients in reverse chronological order. -/
def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j ↦ if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

/-- The first coordinate of the iterated state, or zero in dimension zero. -/
def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

/-- Linear structure on the integer state transition, including singular transitions. -/
def recEnd {N : ℕ} (c : Fin N → ℤ) : Module.End ℤ (Fin N → ℤ) where
  toFun := recStep N c
  map_add' x y := by
    funext j
    simp only [recStep, Pi.add_apply]
    split <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [recStep, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> simp [Finset.mul_sum, mul_left_comm]

/-- Every arithmetic progression of zeros of a linear orbit extends one step backwards
as long as at least `N` periods precede its new start. -/
theorem orbit_zero_backstep {N : ℕ} (T : Module.End ℤ (Fin N → ℤ)) (u : Fin N → ℤ)
    (j : Fin N) {w L : ℕ} (hw : N * L ≤ w)
    (hz : ∀ t : ℕ, (T ^ (w + (t + 1) * L)) u j = 0) : (T ^ w) u j = 0 := by
  by_contra hn
  let v : Fin (N + 1) → Fin N → ℤ := fun i ↦ (T ^ (i.val * L)) u
  have hind : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hi := (Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)).trans hw
      -- Shift the relation so the i-th state is read at w. Later states read as zero.
      let read : (Fin N → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj j).comp (T ^ (w - i.val * L))
      have he (r : Fin (N + 1)) : read (v r) = (T ^ (w - i.val * L + r.val * L)) u j := by
        rw [pow_add, mul_apply_eq_comp]
        rfl
      have h := congrArg read ha
      rw [map_sum, map_zero, Finset.sum_eq_single i] at h
      · rw [map_smul, he, Nat.sub_add_cancel hi, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_right hn
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hr | hr
        · rw [ih r hr, zero_smul, map_zero]
        · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (show i.val < r.val from hr)
          have heq : w - i.val * L + r.val * L = w + (t + 1) * L := by
            rw [ht, Nat.add_assoc, Nat.add_mul, ← Nat.add_assoc, Nat.sub_add_cancel hi]
          rw [map_smul, he, heq, hz, smul_zero]
      · simp
  have hcard := hind.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self N hcard

/-- If the cutoff spans at least `N+1` periods, it already bounds the first zero. -/
theorem skolemBound_of_periodic {P : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hsize : ∀ N M, (N + 1) * P N ≤ B N M) (hper : SkolemZerosPeriodic P B) :
    SkolemBound B := by
  intro N M c u0 hc hu hzero
  by_cases hN : 0 < N
  · obtain ⟨hp, hperiod⟩ := hper N M c u0 hc hu
    let k := Nat.find hzero
    have hk : recSeq N c u0 k = 0 := Nat.find_spec hzero
    refine ⟨k, ?_, hk⟩
    by_contra! hlate
    have hlarge := hsize N M
    rw [Nat.succ_mul] at hlarge
    have hw : N * P N ≤ k - P N := by omega
    apply Nat.find_min hzero (show k - P N < k by omega)
    have horbit (m : ℕ) : (recEnd c ^ m) u0 ⟨0, hN⟩ = recSeq N c u0 m := by
      rw [pow_apply_eq_iterate, recSeq, dite_eq_left hN]
      rfl
    rw [← horbit]
    apply orbit_zero_backstep _ _ _ hw
    intro t
    have heq : k - P N + (t + 1) * P N = k + t * P N := by
      rw [Nat.succ_mul]
      omega
    rw [horbit, heq]
    exact (hperiod k _ hlate (by omega) (Nat.add_mul_mod_self_right _ _ _).symm).mp hk
  · exact ⟨0, Nat.zero_le _, by simp [recSeq, hN]⟩

/-- The explicit periodicity conjecture implies the explicit first-zero conjecture. -/
theorem skolemBound_explicit_of_periodic (h : SkolemZerosPeriodic skolemPeriod skolemExplicit) :
    SkolemBound skolemExplicit := by
  refine skolemBound_of_periodic (fun N M ↦ ?_) h
  unfold skolemExplicit skolemPeriod torsionBound
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end ArithmeticJets.ExplicitBounds
