-- ArithmeticJets/Interpolation/Minimum.lean
module

public import ArithmeticJets.Interpolation.Grid
public import ArithmeticJets.Interpolation.Monic
public import ArithmeticJets.Interpolation.Deletion

/-!
# Consecutive sites minimize the entire obstruction group

The degree-j grid column with its optimal denominator works on arbitrarily long
intervals. Translate such an interval over the given sites. Monic independence
then embeds the grid factors, including their multiplicities, into the quotient.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset AddCommGroup Polynomial

variable {p n m : ℕ} {A : Finset ℤ}

/-- Every finite set admits the same normalized monic columns as the grid. -/
theorem grid_column_on [Fact p.Prime] (m j : ℕ) (A : Finset ℤ) :
    ∃ (f : jets m A) (P : ℤ[X]), (P.Monic ∧ P.natDegree = j) ∧
      ∀ x ∈ A, ((p ^ gridCost p m j : ℕ) : ℤ) * f.val x = P.eval x := by
  let t := A.sup Int.natAbs
  let N := j + 2 * t + 1
  have hsub (x : ℤ) (hx : x ∈ A) : x + t ∈ grid N := by
    have hu : x.natAbs ≤ t := le_sup (f := Int.natAbs) hx
    have he := Int.toNat_of_nonneg (show 0 ≤ x + (t : ℤ) by omega)
    rw [← he, grid_mem]
    unfold N
    omega
  have h := grid_pivot (p := p) m (show j < N by unfold N; omega)
  let f : jets m A := ⟨fun x ↦ (generator h).val (x + t), by
    intro q hq x hx y hy k hd
    exact (generator h).property q hq _ (hsub x hx) _ (hsub y hy) k
      (by rw [add_sub_add_right_eq_sub]; exact hd)⟩
  let B := (grid j).image (fun b ↦ b - (t : ℤ))
  have hi : Function.Injective (fun b : ℤ ↦ b - (t : ℤ)) := fun _ _ he ↦ sub_left_inj.mp he
  refine ⟨f, newton B, ⟨newton_monic _, ?_⟩, ?_⟩
  · rw [newton_degree, card_image_of_injective _ hi, grid,
      card_image_of_injective _ (Nat.cast_injective (R := ℤ)), card_range]
  intro x hx
  change _ * (generator h).val (x + t) = _
  rw [Nat.cast_pow, ← grid_cost, generator_scale h _ (hsub x hx), newton_eval]
  unfold column B
  rw [prod_image hi.injOn]
  exact prod_congr rfl fun b _ ↦ by omega

/-- Each primary component of the grid embeds into that of any larger configuration. -/
theorem grid_primary_embedding [hp : Fact p.Prime] (m : ℕ) (hn : n ≤ A.card) :
    ∃ F : primaryComponent (Obstruction m (grid n)) p →+
        primaryComponent (Obstruction m A) p, Function.Injective F := by
  let l := (List.range n).map (gridCost p m)
  have hl : l.length ≤ A.card := by simpa [l] using hn
  let d (i : Fin l.length) := p ^ l.get i
  have hd (i : Fin l.length) : d i ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have aux (i : Fin l.length) : ∃ (f : jets m A) (P : ℤ[X]), (P.Monic ∧ P.natDegree = i.val) ∧
      ∀ x ∈ A, (d i : ℤ) * f.val x = P.eval x := by
    have he : d i = p ^ gridCost p m i.val := by simp [d, l, List.get_eq_getElem]
    rw [he]
    exact grid_column_on m i.val A
  choose f P hP he using aux
  obtain ⟨F, hF⟩ := monic_embedding hl d hd f P hP he
  obtain ⟨e⟩ := grid_smith (p := p) m n
  let G := F.comp e.toAddMonoidHom
  have hG (x) : G x ∈ primaryComponent (Obstruction m A) p := by
    obtain ⟨k, hk⟩ := x.property
    have hx : p ^ k • x = 0 := Subtype.ext hk
    exact ⟨k, by rw [← map_nsmul, hx, map_zero]⟩
  exact ⟨G.codRestrict _ hG, fun _ _ h ↦ e.injective (hF (congrArg Subtype.val h))⟩

/-- A sharp subgroup bound for every order and configuration, including the empty grid. -/
theorem grid_embedding (m : ℕ) (hn : n ≤ A.card) :
    ∃ F : Obstruction m (grid n) →+ Obstruction m A, Function.Injective F := by
  let D := denominator (grid n) * denominator A
  have hD : D ≠ 0 := mul_ne_zero (denominator_ne _) (denominator_ne _)
  obtain ⟨e⟩ := bounded_decomposition hD (fun u : Obstruction m (grid n) ↦ by
    unfold D
    rw [mul_comm, mul_smul, denominator_kills, smul_zero])
  obtain ⟨g⟩ := bounded_decomposition hD (fun u : Obstruction m A ↦ by
    unfold D
    rw [mul_smul, denominator_kills, smul_zero])
  have aux (p : D.primeFactors) :
      ∃ F : primaryComponent (Obstruction m (grid n)) p.val →+
        primaryComponent (Obstruction m A) p.val, Function.Injective F := by
    have : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    exact grid_primary_embedding m hn
  choose F hF using aux
  let H : Obstruction m (grid n) →+ Obstruction m A :=
    g.symm.toAddMonoidHom.comp (AddMonoidHom.mk' (fun u p ↦ F p (e u p)) (by
      intro u v
      ext p
      simp only [map_add, Pi.add_apply, AddSubgroup.coe_add]))
  refine ⟨H, fun u v h ↦ e.injective ?_⟩
  have hh : (fun p ↦ F p (e u p)) = (fun p ↦ F p (e v p)) := g.symm.injective h
  exact funext fun p ↦ hF p (congrFun hh p)

/-- In particular, the grid gives a sharp divisibility bound for the multiplier. -/
theorem grid_multiplier_dvd (m : ℕ) (hn : n ≤ A.card) :
    multiplier m (grid n) ∣ multiplier m A := by
  obtain ⟨F, hF⟩ := grid_embedding m hn
  apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
  intro u
  apply hF
  rw [map_nsmul, map_zero, multiplier, AddMonoid.exponent_nsmul_eq_zero]

end ArithmeticJets.Interpolation
