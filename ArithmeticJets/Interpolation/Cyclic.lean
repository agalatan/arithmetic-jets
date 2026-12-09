-- ArithmeticJets/Interpolation/Cyclic.lean
module

public import ArithmeticJets.Interpolation.Classification
public import Mathlib.GroupTheory.Exponent

/-! # Reassembling local calculations into global cyclic factors -/

@[expose] public section

namespace ArithmeticJets.Interpolation

open AddCommGroup

noncomputable section

variable {p a b : ℕ} {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- Comparison prime by prime, using the product of two given annihilators. -/
theorem compare_primary (ha : a ≠ 0) (hb : b ≠ 0)
    (hG : ∀ u : G, a • u = 0) (hH : ∀ v : H, b • v = 0)
    (h : ∀ q : ℕ, q.Prime → Nonempty (primaryComponent G q ≃+ primaryComponent H q)) :
    Nonempty (G ≃+ H) := by
  obtain ⟨e⟩ := bounded_decomposition (mul_ne_zero ha hb) (fun u : G ↦ by
    rw [mul_comm, mul_smul, hG, smul_zero])
  obtain ⟨f⟩ := bounded_decomposition (mul_ne_zero ha hb) (fun v : H ↦ by
    rw [mul_smul, hH, smul_zero])
  exact ⟨(e.trans (AddEquiv.piCongrRight fun q ↦
    Classical.choice (h q.val (Nat.mem_primeFactors.mp q.property).1))).trans f.symm⟩

/-- The p-primary component of a product is the product of the components. -/
def primary_pair (G H : Type) [AddCommGroup G] [AddCommGroup H] (p : ℕ) :
    primaryComponent (G × H) p ≃+ primaryComponent G p × primaryComponent H p where
  toFun u := (⟨u.val.1, by
    obtain ⟨n, hn⟩ := u.property
    exact ⟨n, congrArg Prod.fst hn⟩⟩, ⟨u.val.2, by
    obtain ⟨n, hn⟩ := u.property
    exact ⟨n, congrArg Prod.snd hn⟩⟩)
  invFun v := ⟨(v.1.val, v.2.val), by
    obtain ⟨i, hi⟩ := v.1.property
    obtain ⟨j, hj⟩ := v.2.property
    refine ⟨i + j, ?_⟩
    rw [Prod.smul_mk, pow_add, mul_smul _ _ v.2.val, hj, smul_zero, mul_comm, mul_smul, hi,
      smul_zero]
    rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- In a cyclic group the prime-to-p cofactor represents a generator. -/
theorem primary_cyclic (hp : p.Prime) (ha : a ≠ 0) :
    Nonempty (primaryComponent (ZMod a) p ≃+ ZMod (p ^ a.factorization p)) := by
  let d := a / p ^ a.factorization p
  let n := p ^ a.factorization p
  have hd : n * d = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hdn : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.ordCompl_pos p ha).ne'
  have hn : n • (d : ZMod a) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, hd, ZMod.natCast_self]
  have hg : (d : ZMod a) ∈ primaryComponent (ZMod a) p := ⟨a.factorization p, hn⟩
  have hind (c : ℤ) (hc : c • (d : ZMod a) ∈ (⊥ : AddSubgroup (ZMod a))) :
      (n : ℤ) ∣ c := by
    rw [AddSubgroup.mem_bot, zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    have he : (n : ℤ) * d = a := by exact_mod_cast hd
    rw [← he, mul_dvd_mul_iff_right hdn] at hc
    exact hc
  have hgen (u : ZMod a) (hu : u ∈ primaryComponent (ZMod a) p) :
      ∃ c : ℤ, u - c • (d : ZMod a) ∈ (⊥ : AddSubgroup (ZMod a)) := by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨k, hk⟩ := hu
    rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    have hc : IsCoprime (d : ℤ) ((p ^ k : ℕ) : ℤ) :=
      ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp ha)).symm.pow_right k).isCoprime
    obtain ⟨c, rfl⟩ := hc.dvd_of_dvd_mul_left
      ((Int.natCast_dvd_natCast.mpr (Nat.ordCompl_dvd a p)).trans hk)
    exact ⟨c, by simp [zsmul_eq_mul, mul_comm]⟩
  obtain ⟨e⟩ := split_cyclic bot_le _ hg n hn hind hgen
  exact ⟨e.trans AddEquiv.prodUnique⟩

/-- A two-factor local formula gives a global answer without choosing any CRT lifts. -/
theorem assemble_pair {D : ℕ} (hD : D ≠ 0) (hG : ∀ u : G, D • u = 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Nonempty (primaryComponent G p ≃+
      ZMod (p ^ a.factorization p) × ZMod (p ^ b.factorization p))) :
    Nonempty (G ≃+ ZMod a × ZMod b) := by
  apply compare_primary hD (mul_ne_zero ha hb) hG
  · rintro ⟨x, y⟩
    rw [Prod.smul_mk]
    simp [nsmul_eq_mul, Nat.cast_mul]
  · intro p hp
    obtain ⟨e⟩ := h p hp
    obtain ⟨ea⟩ := primary_cyclic hp ha
    obtain ⟨eb⟩ := primary_cyclic hp hb
    exact ⟨(e.trans (ea.prodCongr eb).symm).trans (primary_pair _ _ p).symm⟩

/-- The largest invariant factor is the exponent. -/
theorem exponent_pair (h : Nonempty (G ≃+ ZMod a × ZMod b)) (hd : a ∣ b) :
    AddMonoid.exponent G = b := by
  obtain ⟨e⟩ := h
  have he := Nat.dvd_antisymm (AddMonoidHom.exponent_dvd e.symm.surjective)
    (AddMonoidHom.exponent_dvd e.surjective)
  rw [he, AddMonoid.exponent_prod, ZMod.exponent, ZMod.exponent]
  exact Nat.lcm_eq_right hd

end

end ArithmeticJets.Interpolation
