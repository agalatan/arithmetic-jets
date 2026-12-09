-- ArithmeticJets/Interpolation/Extension.lean
module

public import ArithmeticJets.Interpolation.Quotient

/-!
# Extension from a finite configuration to all integers

Take one nearest neighbour for each relevant prime and combine its residue by CRT.
An exhaustion of the integers gives a global extension. At first order this is precisely
the global IsJet condition after subtracting the base value.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset EuclideanDomain

variable {m : ℕ} {A B : Finset ℤ} {f : ℤ → ℤ}

/-- The residues may be negative and the exponents may vanish. -/
theorem prime_crt (s : Finset ℕ) (e : ℕ → ℕ) (r : ℕ → ℤ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∃ z : ℤ, ∀ p ∈ s, (p : ℤ) ^ e p ∣ z - r p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p t hp ih =>
    obtain ⟨a, ha⟩ := ih (fun q hq ↦ hs q (mem_insert_of_mem hq))
    let M := ∏ q ∈ t, (q : ℤ) ^ e q
    have hc : IsCoprime ((p : ℤ) ^ e p) M := by
      apply IsCoprime.prod_right
      intro q hq
      have hh := Nat.coprime_primes (hs p (mem_insert_self _ _)) (hs q (mem_insert_of_mem hq))
      exact (hh.mpr (by rintro rfl; exact hp hq)).isCoprime.pow
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨a + M * (v * (r p - a)), ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · refine ⟨u * (a - r q), ?_⟩
      linear_combination (r q - a) * huv
    · rw [add_sub_right_comm]
      exact dvd_add (ha q hq) (dvd_mul_of_dvd_left
        (dvd_prod_of_mem (fun l : ℕ ↦ (l : ℤ) ^ e l) hq) _)

/-- One new value can meet all prime-power constraints at once. -/
theorem extend_value (hf : CompatibleOn m A f) (x : ℤ) (hx : x ∉ A) :
    ∃ z : ℤ, ∀ p : ℕ, p.Prime → ∀ y ∈ A, ∀ k : ℕ,
      (p : ℤ) ^ (m + k) ∣ x - y → (p : ℤ) ^ k ∣ z - f y := by
  by_cases ha : A.Nonempty
  · choose b hb hmax using fun p : ℕ ↦
      exists_mem_eq_sup A ha (fun y ↦ padicValInt p (x - y))
    let s := (column A x).natAbs.primeFactors
    obtain ⟨z, hz⟩ := prime_crt s (fun p ↦ padicValInt p (x - b p)) (fun p ↦ f (b p))
      (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1)
    refine ⟨z, ?_⟩
    intro p hp y hy k hd
    by_cases hk : k = 0
    · simp [hk]
    have : Fact p.Prime := ⟨hp⟩
    have hn : x - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hx hy)
    have hle : m + k ≤ padicValInt p (x - b p) := by
      rw [← hmax p]
      exact (((padicValInt_dvd_iff _ _).mp hd).resolve_left hn).trans
        (le_sup (f := fun y ↦ padicValInt p (x - y)) hy)
    have hmem : p ∈ s := by
      refine Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp ?_,
        Int.natAbs_ne_zero.mpr (column_ne hx)⟩
      exact ((dvd_pow_self _ (by omega : m + k ≠ 0)).trans hd).trans
        (dvd_prod_of_mem (fun y ↦ x - y) hy)
    have hb' := (pow_dvd_pow (p : ℤ) hle).trans (padicValInt_dvd _)
    have h₁ := (pow_dvd_pow (p : ℤ) (show k ≤ padicValInt p (x - b p) by omega)).trans
      (hz p hmem)
    have h₂ := hf p hp (b p) (hb p) y hy k (by
      simpa only [sub_sub_sub_cancel_left] using dvd_sub hd hb')
    simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂
  · exact ⟨0, fun _ _ y hy ↦ (ha ⟨y, hy⟩).elim⟩

theorem extend_one (hf : CompatibleOn m A f) (x : ℤ) :
    ∃ g, CompatibleOn m (insert x A) g ∧ ∀ z ∈ A, g z = f z := by
  by_cases hx : x ∈ A
  · exact ⟨f, by rwa [insert_eq_of_mem hx], fun _ _ ↦ rfl⟩
  obtain ⟨u, hu⟩ := extend_value hf x hx
  let g := Function.update f x u
  have he (z : ℤ) (hz : z ∈ A) : g z = f z :=
    Function.update_of_ne (by rintro rfl; exact hx hz) _ _
  have heg : g x = u := Function.update_self _ _ _
  refine ⟨g, ?_, he⟩
  intro p hp y hy z hz k hd
  rcases mem_insert.mp hy with rfl | hyA <;> rcases mem_insert.mp hz with rfl | hzA
  · simp
  · rw [heg, he z hzA]
    exact hu p hp z hzA k hd
  · rw [heg, he y hyA]
    exact dvd_sub_comm.mp (hu p hp y hyA k (dvd_sub_comm.mp hd))
  · rw [he y hyA, he z hzA]
    exact hf p hp y hyA z hzA k hd

/-- Finite extension is surjective for any inclusion, in any insertion order. -/
theorem extend_finset (hf : CompatibleOn m A f) (B : Finset ℤ) :
    ∃ g, CompatibleOn m (A ∪ B) g ∧ ∀ z ∈ A, g z = f z := by
  induction B using Finset.induction_on with
  | empty => exact ⟨f, by simpa using hf, fun _ _ ↦ rfl⟩
  | insert x s _ ih =>
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨u, hu, he'⟩ := extend_one hg x
    rw [union_insert]
    exact ⟨u, hu, fun z hz ↦ (he' z (mem_union_left _ hz)).trans (he z hz)⟩

/-- Extend compatible data to a single function satisfying all congruences on ℤ. -/
theorem extend_integers (hf : CompatibleOn m A f) :
    ∃ g : ℤ → ℤ, (∀ z ∈ A, g z = f z) ∧ ∀ p : ℕ, p.Prime → ∀ x y : ℤ, ∀ k : ℕ,
      (p : ℤ) ^ (m + k) ∣ x - y → (p : ℤ) ^ k ∣ g x - g y := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℤ
  let S (n : ℕ) := A ∪ (range n).image e
  have step (n : ℕ) : S (n + 1) = insert (e n) (S n) := by
    simp only [S, range_add_one, image_insert, union_insert]
  have hstep (n : ℕ) (u : jets m (S n)) :
      ∃ v : jets m (S (n + 1)), ∀ z ∈ S n, v.val z = u.val z := by
    obtain ⟨v, hv, heq⟩ := extend_one (show CompatibleOn m (S n) u.val from u.property) (e n)
    exact ⟨⟨v, by rw [step]; exact hv⟩, heq⟩
  choose next hnext using hstep
  let U : ∀ n : ℕ, jets m (S n) := Nat.rec (motive := fun n ↦ ↥(jets m (S n)))
    ⟨f, by simp only [S, range_zero, image_empty, union_empty]; exact hf⟩ next
  have stable {z : ℤ} {i j : ℕ} (hi : z ∈ S i) (hij : i ≤ j) :
      z ∈ S j ∧ (U j).val z = (U i).val z := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨hi, rfl⟩
    | succ n _ ih =>
      exact ⟨by rw [step]; exact mem_insert_of_mem ih.1,
        (hnext n (U n) z ih.1).trans ih.2⟩
  let t (x : ℤ) := Function.surjInv he x + 1
  have ht (x : ℤ) : x ∈ S (t x) :=
    mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_self _),
      Function.surjInv_eq he x⟩)
  refine ⟨fun x ↦ (U (t x)).val x, fun z hz ↦
    (stable (i := 0) (mem_union_left _ hz) (Nat.zero_le (t z))).2, ?_⟩
  intro p hp x y k hd
  obtain ⟨hx, ex⟩ := stable (ht x) (le_max_left (t x) (t y))
  obtain ⟨hy, ey⟩ := stable (ht y) (le_max_right (t x) (t y))
  dsimp only
  rw [← ex, ← ey]
  exact (U _).property p hp x hx y hy k hd

/-- The order-one quotient is genuinely about global jets, also when A omits zero. -/
theorem global_jet_iff (A : Finset ℤ) (f : ℤ → ℤ) :
    CompatibleOn 1 A f ↔ ∃ D : ℤ → ℤ, IsJet divRadical D ∧
      ∃ c : ℤ, ∀ z ∈ A, f z = D z + c := by
  constructor
  · intro hf
    obtain ⟨g, he, hg⟩ := extend_integers hf
    refine ⟨fun z ↦ g z - g 0, ⟨sub_self _, fun x y ↦ ?_⟩, g 0, fun z hz ↦ ?_⟩
    · rw [sub_sub_sub_cancel_right, core_iff]
      exact fun p hp ↦ hg p hp x y
    · rw [sub_add_cancel, he z hz]
  · rintro ⟨D, hD, c, he⟩
    apply (compatible_one A f).mpr
    intro x hx y hy
    rw [he x hx, he y hy, add_sub_add_right_eq_sub]
    exact hD.2 x y

end ArithmeticJets.Interpolation
