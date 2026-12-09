-- ArithmeticJets/Interpolation/Triple.lean
module

public import ArithmeticJets.Interpolation.Cyclic

/-!
# Three sites without primitivity

If g is the common divisor of the gaps and R the radical of their product, the
two invariant factors are rad(g) and g R. This is a specialization of the same
greedy algorithm, including when a prime divides all three gaps.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset AddCommGroup UniqueFactorizationMonoid

noncomputable section

variable {p : ℕ} {x y z : ℤ}

def content (x y z : ℤ) := Nat.gcd (y - x).natAbs (z - x).natAbs

def gapProduct (x y z : ℤ) := (y - x).natAbs * (z - x).natAbs * (z - y).natAbs

theorem radical_val (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (radical n).factorization p = min (n.factorization p) 1 := by
  have he := (Nat.squarefree_iff_factorization_le_one radical_ne_zero).mp
    (squarefree_radical (a := n)) p
  have h := (hp.dvd_iff_one_le_factorization (n := radical n) radical_ne_zero).symm.trans
    ((dvd_radical_iff_of_irreducible hp.prime.irreducible hn).trans
      (hp.dvd_iff_one_le_factorization hn))
  omega

/-- Every pair of gaps has the same minimum valuation. -/
theorem val_triangle [Fact p.Prime] (hxy : y ≠ x) (hyz : z ≠ y) :
    min (padicValInt p (z - x)) (padicValInt p (z - y)) =
      min (padicValInt p (y - x)) (padicValInt p (z - x)) := by
  have aux (a b : ℤ) (hab : a - b ≠ 0) :
      min (padicValInt p a) (padicValInt p b) ≤ padicValInt p (a - b) := by
    apply Or.resolve_left ((padicValInt_dvd_iff _ _).mp _) hab
    exact dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans (padicValInt_dvd _))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (padicValInt_dvd _))
  have hl := aux (z - x) (z - y) (by rw [sub_sub_sub_cancel_left]; exact sub_ne_zero.mpr hxy)
  have hr := aux (z - x) (y - x) (by rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.mpr hyz)
  rw [sub_sub_sub_cancel_left] at hl
  rw [sub_sub_sub_cancel_right] at hr
  omega

theorem cost_singleton (p m : ℕ) (x y : ℤ) :
    cost p m {x} y = min (padicValInt p (y - x)) m := by
  simp only [cost, weight, sum_singleton, forced, sup_singleton]
  omega

/-- Order the other two points by proximity to the first, farthest first. -/
theorem three_ordered [hp : Fact p.Prime] (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y)
    (hord : padicValInt p (y - x) ≤ padicValInt p (z - x)) :
    Greedy p 1 {x, y, z} ∅ [0, (radical (content x y z)).factorization p,
      (content x y z * radical (gapProduct x y z)).factorization p] := by
  have ha := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy)
  have hb := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hyz)
  have hc := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxz)
  have hg : content x y z ≠ 0 := Nat.gcd_ne_zero_left ha
  have hd : gapProduct x y z ≠ 0 := mul_ne_zero (mul_ne_zero ha hc) hb
  have hgval : (content x y z).factorization p =
      min (padicValInt p (y - x)) (padicValInt p (z - x)) := by
    rw [content, Nat.factorization_gcd ha hc, Finsupp.inf_apply,
      Nat.factorization_def _ hp.out, Nat.factorization_def _ hp.out]
    rfl
  have hdval : (gapProduct x y z).factorization p =
      padicValInt p (y - x) + padicValInt p (z - x) + padicValInt p (z - y) := by
    rw [gapProduct, Nat.factorization_mul (mul_ne_zero ha hc) hb, Nat.factorization_mul ha hc]
    simp only [Finsupp.add_apply, Nat.factorization_def _ hp.out, padicValInt]
  have h₀ : Pivot p 1 {x, y, z} ∅ x := by simp [Pivot, cost, weight, forced]
  have h₁ : Pivot p 1 {x, y, z} {x} y := by
    refine ⟨by simp, by simp [hxy], ?_⟩
    intro w hw hn
    simp only [mem_insert, mem_singleton] at hw hn
    rcases hw with rfl | rfl | rfl
    · exact (hn rfl).elim
    · exact le_rfl
    · rw [cost_singleton, cost_singleton]
      omega
  have h₂ : Pivot p 1 {x, y, z} {y, x} z := by
    refine ⟨by simp, by simp [hxz, hyz], ?_⟩
    intro w hw hn
    have he : w = z := by simp only [mem_insert, mem_singleton] at hw hn; tauto
    rw [he]
  have run := Greedy.next h₀ (Greedy.next h₁ (Greedy.next h₂ (.done (by
    simp [Finset.subset_iff]))))
  have hfirst : cost p 1 ∅ x = 0 := by simp [cost, weight]
  have hsecond : cost p 1 {x} y = (radical (content x y z)).factorization p := by
    rw [cost_singleton, radical_val hp.out hg, hgval]
    omega
  have hlast : cost p 1 {y, x} z =
      (content x y z * radical (gapProduct x y z)).factorization p := by
    rw [Nat.factorization_mul hg radical_ne_zero, Finsupp.add_apply, radical_val hp.out hd,
      hdval, hgval, cost, weight, sum_pair hxy, forced, sup_insert, sup_singleton]
    have := val_triangle (p := p) hxy hyz
    omega
  rw [hfirst, insert_empty_eq, hsecond, hlast] at run
  exact run

theorem three_greedy [Fact p.Prime] (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) :
    Greedy p 1 {x, y, z} ∅ [0, (radical (content x y z)).factorization p,
      (content x y z * radical (gapProduct x y z)).factorization p] := by
  rcases le_total (padicValInt p (y - x)) (padicValInt p (z - x)) with h | h
  · exact three_ordered hxy hxz hyz h
  have he := three_ordered hxz hxy (Ne.symm hyz) h
  have hprod : gapProduct x z y = gapProduct x y z := by
    unfold gapProduct
    rw [mul_comm (z - x).natAbs, ← neg_sub z y, Int.natAbs_neg]
  have hc : content x z y = content x y z := Nat.gcd_comm _ _
  rw [hprod, hc, show ({x, z, y} : Finset ℤ) = {x, y, z} by ext; simp; tauto] at he
  exact he

theorem blocks_three (p a b : ℕ) :
    Nonempty (Blocks p [0, a, b] ≃+ ZMod (p ^ a) × ZMod (p ^ b)) := by
  have : Subsingleton (Blocks p []) := ⟨fun u v ↦ funext fun i ↦ Fin.elim0 i⟩
  let := uniqueOfSubsingleton (0 : Blocks p [])
  let e := (blocks_cons p b []).trans AddEquiv.prodUnique
  let f := (blocks_cons p a [b]).trans ((AddEquiv.refl _).prodCongr e)
  have h : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  let := uniqueOfSubsingleton (0 : ZMod (p ^ 0))
  exact ⟨((blocks_cons p 0 [a, b]).trans AddEquiv.uniqueProd).trans f⟩

/-- Both Smith factors, with no primitivity or ordering hypothesis. -/
theorem triple_smith (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) :
    Nonempty (Obstruction 1 {x, y, z} ≃+
      ZMod (radical (content x y z)) × ZMod (content x y z * radical (gapProduct x y z))) := by
  have hg : content x y z ≠ 0 :=
    Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hxy))
  apply assemble_pair (denominator_ne _) (denominator_kills _ _) radical_ne_zero
    (mul_ne_zero hg radical_ne_zero)
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := primary_smith (three_greedy (p := p) hxy hxz hyz)
  obtain ⟨f⟩ := blocks_three p ((radical (content x y z)).factorization p)
    ((content x y z * radical (gapProduct x y z)).factorization p)
  exact ⟨e.trans f⟩

theorem triple_exponent (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) :
    AddMonoid.exponent (Obstruction 1 {x, y, z}) = content x y z * radical (gapProduct x y z) :=
  exponent_pair (triple_smith hxy hxz hyz) (dvd_mul_of_dvd_left radical_dvd_self _)

end

end ArithmeticJets.Interpolation
