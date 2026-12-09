-- ArithmeticJets/Interpolation/Deletion.lean
module

public import ArithmeticJets.Interpolation.Classification
public import ArithmeticJets.Interpolation.Extension
public import Mathlib.GroupTheory.Exponent

/-!
# An order-free formula for the least universal interpolation multiplier

The largest cyclic factor can be read directly from the original distance matrix.
A jet supported at one site realizes each local lower bound. Conversely every greedy
cost is bounded by the cost of inserting the same site last.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset AddCommGroup Polynomial

noncomputable section

/-- Least common interpolation multiplier. -/
def multiplier (m : ℕ) (A : Finset ℤ) := AddMonoid.exponent (Obstruction m A)

theorem multiplier_pos (m : ℕ) (A : Finset ℤ) : 0 < multiplier m A :=
  AddMonoid.exponent_pos_of_exists _ (denominator_ne A).bot_lt (denominator_kills m A)

theorem multiplier_dvd_iff (m : ℕ) (A : Finset ℤ) (n : ℕ) :
    multiplier m A ∣ n ↔ ∀ f, CompatibleOn m A f →
      ∃ P : ℤ[X], ∀ x ∈ A, (n : ℤ) * f x = P.eval x := by
  rw [multiplier, AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  have aux (f : jets m A) : n • project m A f = 0 ↔
      ∃ P : ℤ[X], ∀ x ∈ A, (n : ℤ) * f.val x = P.eval x := by
    rw [← map_nsmul, project_zero]
    simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
  constructor
  · exact fun h f hf ↦ (aux ⟨f, hf⟩).mp (h _)
  · intro h u
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (polys m A) u
    exact (aux f).mpr (h f.val f.property)

/-- Restriction is onto by finite extension, so exponents divide. -/
theorem multiplier_dvd (m : ℕ) {A B : Finset ℤ} (h : A ⊆ B) :
    multiplier m A ∣ multiplier m B := by
  apply (multiplier_dvd_iff _ _ _).mpr
  intro f hf
  obtain ⟨g, hg, he⟩ := extend_finset hf B
  rw [union_eq_right.mpr h] at hg
  obtain ⟨P, hP⟩ := (multiplier_dvd_iff m B _).mp dvd_rfl g hg
  exact ⟨P, fun z hz ↦ by rw [← he z hz, hP z (h hz)]⟩

variable {p m : ℕ} {A B : Finset ℤ} {x : ℤ}

theorem cost_mono (p m : ℕ) (h : B ⊆ A) (x : ℤ) : cost p m B x ≤ cost p m A x := by
  have aux (s : Finset ℤ) : cost p m B x ≤ cost p m (B ∪ s) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s _ ih =>
      rw [union_insert]
      by_cases hy : y ∈ B ∪ s
      · rwa [insert_eq_of_mem hy]
      exact ih.trans (cost_insert p m hy x)
  simpa only [union_eq_right.mpr h] using aux A

/-- Maximum denominator obtained by deleting just one site. -/
def deletionMax (p m : ℕ) (A : Finset ℤ) : ℕ :=
  A.sup fun x ↦ cost p m (A.erase x) x

theorem greedy_upper {l : List ℕ} (h : Greedy p m A B l) (hB : B ⊆ A) :
    ∀ e ∈ l, e ≤ deletionMax p m A := by
  induction h with
  | done => simp
  | @next s z l hz _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (cost_mono p m (subset_erase.mpr ⟨hB, hz.2.1⟩) z).trans
        (le_sup (f := fun z ↦ cost p m (A.erase z) z) hz.1)
    · exact ih (insert_subset hz.1 hB) e he

theorem deletion_kills [Fact p.Prime] (m : ℕ) (A : Finset ℤ)
    (u : primaryComponent (Obstruction m A) p) : p ^ deletionMax p m A • u = 0 := by
  obtain ⟨l, hl⟩ := greedy_exists p m A ∅
  obtain ⟨e⟩ := primary_smith hl
  apply e.injective
  rw [map_nsmul, map_zero]
  funext i
  have hd := Nat.pow_dvd_pow p (greedy_upper hl (empty_subset _) _ (l.get_mem i))
  rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  rfl

/-- The order at a single site gives a lower bound, even if it is never selected last. -/
theorem deletion_dvd [Fact p.Prime] (m : ℕ) (hx : x ∈ A) :
    p ^ cost p m (A.erase x) x ∣ multiplier m A := by
  have hpiv : Pivot p m A (A.erase x) x := by
    refine ⟨hx, notMem_erase _ _, fun y hy hn ↦ ?_⟩
    have he : y = x := Classical.byContradiction fun h ↦ hn (mem_erase.mpr ⟨h, hy⟩)
    rw [he]
  rw [← Int.natCast_dvd_natCast, Nat.cast_pow]
  apply pivot_exact (erase_subset _ _) hpiv
  rw [natCast_zsmul, multiplier, AddMonoid.exponent_nsmul_eq_zero]
  exact AddSubgroup.zero_mem _

/-- Exact, prime by prime, without running the greedy order. -/
theorem multiplier_val (hp : p.Prime) (m : ℕ) (A : Finset ℤ) :
    (multiplier m A).factorization p = deletionMax p m A := by
  have : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · let D := denominator A
    let d := D / p ^ D.factorization p
    have hd : multiplier m A ∣ p ^ deletionMax p m A * d := by
      apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
      intro u
      rw [mul_smul]
      have hmem : d • u ∈ primaryComponent (Obstruction m A) p := by
        refine ⟨D.factorization p, ?_⟩
        rw [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self]
        exact denominator_kills m A u
      exact congrArg Subtype.val (deletion_kills m A ⟨_, hmem⟩)
    have hc : p.Coprime d :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (denominator_ne A))
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      ((hc.pow_left _).dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans hd))
  · apply Finset.sup_le
    intro x hx
    exact (hp.pow_dvd_iff_le_factorization (multiplier_pos m A).ne').mp (deletion_dvd m hx)

end

end ArithmeticJets.Interpolation
