-- ArithmeticJets/Interpolation/Classification.lean
module

public import ArithmeticJets.Interpolation.Primary

/-!
# The global elementary-divisor decomposition

The product of the Lagrange denominators kills the group. Only the primes of this
explicit nonzero integer are needed. The primary summands are computed by independent
greedy runs, so no simultaneous ordering at all primes is required.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset Polynomial AddCommGroup

noncomputable section

section CRT

variable {G : Type*} [AddCommGroup G] {D p : ℕ}

/-- The prime-to-p factor of an annihilator kills all other primary components. -/
theorem complementary_dvd (hD : ∀ u : G, D • u = 0)
    {q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (u : primaryComponent G q) :
    (D / p ^ D.factorization p) • u.val = 0 := by
  obtain ⟨k, hk⟩ := u.property
  have hc := (((Nat.coprime_primes hq hp).mpr hne).pow_left k).pow_right (D.factorization p)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  apply (hc.coprime_dvd_left (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)).dvd_of_dvd_mul_left
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hD u.val)

/-- An element annihilated by D and every prime-to-p complement must vanish. -/
theorem complementary_zero (hD : D ≠ 0) {u : G} (hu : D • u = 0)
    (h : ∀ p ∈ D.primeFactors, (D / p ^ D.factorization p) • u = 0) : u = 0 := by
  have he : addOrderOf u = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    have hm := Nat.mem_primeFactors.mpr
      ⟨hp, hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu), hD⟩
    exact Nat.not_dvd_ordCompl hp hD
      (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h p hm)))
  simpa only [one_smul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq he))

/-- The primary summation map is an isomorphism for any group killed by D. -/
theorem bounded_decomposition (hD : D ≠ 0) (h : ∀ u : G, D • u = 0) :
    Nonempty (G ≃+ ((p : D.primeFactors) → primaryComponent G p.val)) := by
  classical
  let F : ((p : D.primeFactors) → primaryComponent G p.val) →+ G :=
    { toFun := fun u ↦ ∑ p, (u p).val
      map_zero' := by simp
      map_add' := by intro u v; simp [sum_add_distrib] }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change ∑ p, (u p).val = (0 : G) at hu
    funext p
    have hp := (Nat.mem_primeFactors.mp p.property).1
    have he := congrArg (fun z : G ↦ (D / p.val ^ D.factorization p.val) • z) hu
    simp only [smul_sum, smul_zero] at he
    rw [sum_eq_single_of_mem p (mem_univ _) (fun q _ hn ↦ complementary_dvd h hp
      (Nat.mem_primeFactors.mp q.property).1 (fun e ↦ hn (Subtype.ext e)) (u q))] at he
    obtain ⟨k, hk⟩ := (u p).property
    have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hD)).pow_left k
    have ho := (hc.coprime_dvd_left (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)).eq_one_of_dvd
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
    apply Subtype.ext
    change (u p).val = (0 : G)
    simpa only [one_smul] using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho))
  have surj : Function.Surjective F := by
    intro u
    apply AddMonoidHom.mem_range.mp
    rw [← QuotientAddGroup.eq_zero_iff]
    let π := QuotientAddGroup.mk' F.range
    change π u = 0
    apply complementary_zero hD (by rw [← map_nsmul, h, map_zero])
    intro p hp
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    let i : D.primeFactors := ⟨p, hp⟩
    let v : primaryComponent G i.val :=
      ⟨(D / p ^ D.factorization p) • u, D.factorization p, by
        change p ^ D.factorization p • (D / p ^ D.factorization p) • u = 0
        rw [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self, h]⟩
    refine ⟨Pi.single i v, ?_⟩
    change ∑ j, (Pi.single (M := fun q : D.primeFactors ↦
      ↥(primaryComponent G q.val)) i v j).val = v.val
    rw [sum_eq_single_of_mem i (mem_univ _) (by
      intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      rfl), Pi.single_eq_same]
  exact ⟨(AddEquiv.ofBijective F ⟨inj, surj⟩).symm⟩

end CRT

/-- A common denominator, the absolute square of the Vandermonde determinant. -/
def denominator (A : Finset ℤ) : ℕ := ∏ x ∈ A, (column (A.erase x) x).natAbs

theorem denominator_ne (A : Finset ℤ) : denominator A ≠ 0 :=
  prod_ne_zero_iff.mpr fun x _ ↦ Int.natAbs_ne_zero.mpr (column_ne (notMem_erase x A))

theorem denominator_kills (m : ℕ) (A : Finset ℤ) (u : Obstruction m A) :
    denominator A • u = 0 := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (polys m A) u
  change denominator A • project m A f = 0
  rw [← map_nsmul, project_zero]
  let d (x : ℤ) := column (A.erase x) x
  let c (x : ℤ) := (denominator A : ℤ) / d x * f.val x
  refine ⟨∑ x ∈ A, C (c x) * newton (A.erase x), fun z hz ↦ ?_⟩
  rw [Polynomial.eval_finsetSum, sum_eq_single_of_mem z hz]
  · have hd : d z ∣ (denominator A : ℤ) := by
      rw [← Int.natAbs_dvd, Int.natCast_dvd, Int.natAbs_natCast]
      exact dvd_prod_of_mem (fun x ↦ (d x).natAbs) hz
    rw [eval_mul, eval_C, newton_eval]
    change (denominator A • f.val z) = c z * d z
    unfold c
    rw [nsmul_eq_mul, mul_right_comm, Int.ediv_mul_cancel hd]
  · intro y _ hne
    rw [eval_mul, newton_eval, column_zero (mem_erase.mpr ⟨Ne.symm hne, hz⟩), mul_zero]

/-- Every configuration has a finite list of independent cyclic factors, computed
prime by prime. This includes the empty set and every order m, even zero. -/
theorem smith (m : ℕ) (A : Finset ℤ) :
    ∃ L : (denominator A).primeFactors → List ℕ,
      (∀ p, Greedy p.val m A ∅ (L p) ∧ (L p).length = A.card ∧ (L p).Pairwise (· ≤ ·)) ∧
      Nonempty (Obstruction m A ≃+ ((p : (denominator A).primeFactors) → Blocks p.val (L p))) := by
  choose L hL using fun p : (denominator A).primeFactors ↦ greedy_exists p.val m A ∅
  refine ⟨L, fun p ↦ ⟨hL p, by simpa using greedy_length (hL p), greedy_sorted (hL p)⟩, ?_⟩
  obtain ⟨e⟩ := bounded_decomposition (denominator_ne A) (denominator_kills m A)
  refine ⟨e.trans (AddEquiv.piCongrRight fun p ↦ ?_)⟩
  have : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  exact Classical.choice (primary_smith (hL p))

theorem obstruction_finite (m : ℕ) (A : Finset ℤ) : Finite (Obstruction m A) := by
  obtain ⟨L, _, ⟨e⟩⟩ := smith m A
  apply Nat.card_pos_iff.mp _ |>.2
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  apply Finset.prod_pos
  intro p _
  rw [blocks_card]
  exact pow_pos (Nat.mem_primeFactors.mp p.property).1.pos _

end

end ArithmeticJets.Interpolation
