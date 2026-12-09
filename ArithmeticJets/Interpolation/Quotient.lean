-- ArithmeticJets/Interpolation/Quotient.lean
module

public import ArithmeticJets.Interpolation.Newton
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Splitting the primary obstruction group one site at a time

Work integrally. A normalized Newton column has exact order modulo the next vanishing
subgroup. Its pivot value divides every representative vanishing on the previous sites
whose class has p-power order. Thus the split is inside the original quotient.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset Polynomial

noncomputable section

variable {A B : Finset ℤ} {m p : ℕ} {x : ℤ}

/-- Functions away from A are immaterial and are killed by the polynomial subgroup. -/
def jets (m : ℕ) (A : Finset ℤ) : AddSubgroup (ℤ → ℤ) where
  carrier := {f | CompatibleOn m A f}
  zero_mem' := by
    intro q hq u hu v hv j hd
    simp
  add_mem' := by
    intro f g hf hg q hq u hu v hv j hd
    simp only [Pi.add_apply, add_sub_add_comm]
    exact dvd_add (hf q hq u hu v hv j hd) (hg q hq u hu v hv j hd)
  neg_mem' := by
    intro f hf q hq u hu v hv j hd
    simp only [Pi.neg_apply, neg_sub_neg]
    exact dvd_sub_comm.mp (hf q hq u hu v hv j hd)

/-- Polynomial values, including all representatives of zero off the configuration. -/
def polys (m : ℕ) (A : Finset ℤ) : AddSubgroup (jets m A) where
  carrier := {f | ∃ P : ℤ[X], ∀ z ∈ A, f.val z = P.eval z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun z hz ↦ by simp [hP z hz, hQ z hz]⟩
  neg_mem' := by
    rintro f ⟨P, hP⟩
    exact ⟨-P, fun z hz ↦ by simp [hP z hz]⟩

/-- The actual abelian group of interpolation obstructions. -/
abbrev Obstruction (m : ℕ) (A : Finset ℤ) := (jets m A) ⧸ (polys m A)

def project (m : ℕ) (A : Finset ℤ) : jets m A →+ Obstruction m A :=
  QuotientAddGroup.mk' (polys m A)

theorem project_zero {f : jets m A} : project m A f = 0 ↔
    ∃ P : ℤ[X], ∀ z ∈ A, f.val z = P.eval z :=
  QuotientAddGroup.eq_zero_iff f

theorem project_eq {f g : jets m A} : project m A f = project m A g ↔
    ∃ P : ℤ[X], ∀ z ∈ A, f.val z - g.val z = P.eval z :=
  QuotientAddGroup.eq_iff_sub_mem

/-- Classes admitting a representative that vanishes on the selected sites. -/
def vanish (m : ℕ) (A B : Finset ℤ) : AddSubgroup (Obstruction m A) where
  carrier := {u | ∃ f : jets m A, project m A f = u ∧ ∀ z ∈ B, f.val z = 0}
  zero_mem' := ⟨0, map_zero _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, map_add _ _ _, fun z hz ↦ by simp [hf z hz, hg z hz]⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, map_neg _ _, fun z hz ↦ by simp [hf z hz]⟩

/-- Filtration of the p-primary component by vanishing on B. -/
def stage (p m : ℕ) (A B : Finset ℤ) : AddSubgroup (Obstruction m A) :=
  AddCommGroup.primaryComponent (Obstruction m A) p ⊓ vanish m A B

theorem stage_empty (p m : ℕ) (A : Finset ℤ) :
    stage p m A ∅ = AddCommGroup.primaryComponent (Obstruction m A) p := by
  apply inf_eq_left.mpr
  intro u _
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective (polys m A) u
  exact ⟨f, hf, by simp⟩

theorem stage_step (p m : ℕ) (A B : Finset ℤ) (x : ℤ) :
    stage p m A (insert x B) ≤ stage p m A B := by
  rintro _ ⟨ht, f, rfl, hf⟩
  exact ⟨ht, f, rfl, fun z hz ↦ hf z (mem_insert_of_mem hz)⟩

theorem stage_last (p m : ℕ) (A : Finset ℤ) (h : A ⊆ B) :
    ∀ u ∈ stage p m A B, u = 0 := by
  rintro _ ⟨_, f, rfl, hf⟩
  exact project_zero.mpr ⟨0, fun z hz ↦ by rw [hf z (h hz), eval_zero]⟩

/-- Successive division by monic linear factors needs no comaximality. -/
theorem column_dvd_eval (B : Finset ℤ) (P : ℤ[X]) (h : ∀ b ∈ B, P.eval b = 0) (x : ℤ) :
    column B x ∣ P.eval x := by
  induction B using Finset.induction_on generalizing P with
  | empty => simp [column]
  | @insert b s hb ih =>
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot b from h b (by simp))
    have hQ (z : ℤ) (hz : z ∈ s) : Q.eval z = 0 := by
      have hh := h z (mem_insert_of_mem hz)
      rw [eval_mul, eval_sub, eval_X, eval_C] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (by rintro rfl; exact hb hz))
    rw [column_insert hb, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_dvd_mul_left _ (ih Q hQ)

/-- Cancel the prime-to-p part of a denominator by testing prime powers. -/
theorem cancel_away {d a : ℤ} {n : ℕ} [hp : Fact p.Prime] (hd : d ≠ 0)
    (h : d ∣ (p : ℤ) ^ n * a) (hv : (p : ℤ) ^ padicValInt p d ∣ a) : d ∣ a := by
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hqk
  rw [← Int.natCast_dvd, Nat.cast_pow] at hqk ⊢
  by_cases he : q = p
  · subst q
    exact (pow_dvd_pow _ (((padicValInt_dvd_iff _ _).mp hqk).resolve_left hd)).trans hv
  · have hc : IsCoprime (q : ℤ) p := ((Nat.coprime_primes hq hp.out).mpr he).isCoprime
    exact hc.pow.dvd_of_dvd_mul_left (hqk.trans h)

/-- The normalized column of a greedy pivot, viewed in the jet lattice. -/
def generator [Fact p.Prime] (h : Pivot p m A B x) : jets m A :=
  ⟨normalized p (cost p m B x) B, normalized_jet h⟩

theorem generator_zero [Fact p.Prime] (h : Pivot p m A B x) (z : ℤ) (hz : z ∈ B) :
    (generator h).val z = 0 := by
  change normalized p _ B z = 0
  simp [normalized, column_zero hz]

theorem generator_scale [Fact p.Prime] (h : Pivot p m A B x) (z : ℤ) (hz : z ∈ A) :
    (p : ℤ) ^ cost p m B x * (generator h).val z = column B z :=
  scaled h hz

theorem generator_killed [Fact p.Prime] (h : Pivot p m A B x) :
    (p ^ cost p m B x : ℕ) • project m A (generator h) = 0 := by
  rw [← map_nsmul, project_zero]
  refine ⟨newton B, fun z hz ↦ ?_⟩
  simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  rw [newton_eval, generator_scale h z hz]

theorem generator_mem [Fact p.Prime] (h : Pivot p m A B x) :
    project m A (generator h) ∈ stage p m A B :=
  ⟨⟨_, generator_killed h⟩, generator h, rfl, generator_zero h⟩

theorem pivot_value [hp : Fact p.Prime] (h : Pivot p m A B x) :
    (generator h).val x ≠ 0 ∧ padicValInt p ((generator h).val x) = forced p m B x := by
  have hn := column_ne h.2.1
  have hs := generator_scale h x h.1
  have hg : (generator h).val x ≠ 0 := fun he ↦ hn (by rw [← hs, he, mul_zero])
  have hv (k : ℕ) : padicValInt p ((p : ℤ) ^ k) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, padicValInt_mul_eq_succ _ (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)),
        ih]
  refine ⟨hg, ?_⟩
  have he := column_val (p := p) h.2.1
  rw [← hs, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) hg, hv] at he
  exact Nat.add_left_cancel (he.trans (cost_add p m B x).symm)

/-- Independence. A multiple can pass to the next vanishing subgroup only if it is zero. -/
theorem pivot_exact [Fact p.Prime] (hB : B ⊆ A) (h : Pivot p m A B x) (c : ℤ)
    (hc : c • project m A (generator h) ∈ vanish m A (insert x B)) :
    (p : ℤ) ^ cost p m B x ∣ c := by
  obtain ⟨f, hf, hz⟩ := hc
  rw [← map_zsmul] at hf
  obtain ⟨P, hP⟩ := project_eq.mp hf.symm
  simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, zsmul_eq_mul] at hP
  have hd := column_dvd_eval B P (fun b hb ↦ by
    rw [← hP b (hB hb), generator_zero h b hb, hz b (mem_insert_of_mem hb), mul_zero,
      sub_zero]) x
  rw [← hP x h.1, hz x (mem_insert_self _ _), sub_zero, ← generator_scale h x h.1] at hd
  exact (mul_dvd_mul_iff_right (pivot_value h).1).mp hd

/-- Generation. A torsion representative can be cleared at the pivot integrally. -/
theorem pivot_divides [hp : Fact p.Prime] (hB : B ⊆ A) (h : Pivot p m A B x)
    (f : jets m A) (hz : ∀ z ∈ B, f.val z = 0)
    (ht : project m A f ∈ AddCommGroup.primaryComponent (Obstruction m A) p) :
    (generator h).val x ∣ f.val x := by
  obtain ⟨n, hn⟩ := ht
  rw [← map_nsmul, project_zero] at hn
  obtain ⟨P, hP⟩ := hn
  simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at hP
  have hd := column_dvd_eval B P (fun b hb ↦ by rw [← hP b (hB hb), hz b hb, mul_zero]) x
  rw [← hP x h.1, ← generator_scale h x h.1] at hd
  refine cancel_away (pivot_value h).1 ((dvd_mul_left _ _).trans hd) ?_
  rw [(pivot_value h).2]
  exact forced_dvd f.property hp.out hB hz h.1

end

end ArithmeticJets.Interpolation
