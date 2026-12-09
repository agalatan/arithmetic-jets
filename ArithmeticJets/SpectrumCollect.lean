-- ArithmeticJets/SpectrumCollect.lean
module

public import ArithmeticJets.RealSignDominance

/-! # Collecting real characteristic roots on parity subsequences -/

@[expose] public section

namespace ArithmeticJets.RealSign

/-- On a fixed parity, all terms with the same squared base contribute to one amplitude. -/
noncomputable def grouped {k : ℕ} (b c : Fin k → ℝ) (r : ℕ) (i : Fin k) : ℝ :=
  ∑ j : Fin k with b j ^ 2 = b i ^ 2, c j * b j ^ r

/-- A nonzero simple real root has at most one other root with the same square. -/
theorem grouped_cases {k : ℕ} (b c : Fin k → ℝ) (hb : Function.Injective b)
    (hp : ∀ i, b i ≠ 0) (r : ℕ) (i : Fin k) :
    grouped b c r i = c i * b i ^ r ∨
    ∃ j, j ≠ i ∧ b j = -b i ∧ grouped b c r i = c i * b i ^ r + c j * b j ^ r := by
  unfold grouped
  by_cases hn : ∃ j, b j = -b i
  · obtain ⟨j, hj⟩ := hn
    have hji : j ≠ i := by
      intro he
      rw [he] at hj
      exact hp i (by linarith)
    refine Or.inr ⟨j, hji, hj, ?_⟩
    have hs : (Finset.univ.filter fun l ↦ b l ^ 2 = b i ^ 2) = {i, j} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg, ← hj, hb.eq_iff]
    rw [hs, Finset.sum_pair hji.symm]
  · left
    push Not at hn
    have hs : (Finset.univ.filter fun l ↦ b l ^ 2 = b i ^ 2) = {i} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        sq_eq_sq_iff_eq_or_eq_neg, hn l, or_false, hb.eq_iff]
    rw [hs, Finset.sum_singleton]

/-- Collapse equal squares, drop zero amplitudes, and choose the largest remaining square.
If the parity cancels completely, it supplies the zero alternative of the sign test. -/
theorem spectrum_collect {k B : ℕ} (u : ℕ → ℤ) (b c : Fin k → ℝ) (hp : ∀ i, b i ≠ 0)
    (hc : ∀ n : ℕ, (u n : ℝ) = ∑ i, c i * b i ^ n) (r : ℕ)
    (ha : ∀ i j, grouped b c r i ≠ 0 → grouped b c r j ≠ 0 →
      |grouped b c r i| ≤ (B : ℝ) ^ (18 * k) * |grouped b c r j|)
    (hg : ∀ i j, b i ^ 2 < b j ^ 2 →
      (1 + 1 / (B : ℝ) ^ (2 * (k - 1))) * b i ^ 2 ≤ b j ^ 2) :
    Separated (fun m ↦ u (2 * m + r)) k B (B ^ (2 * (k - 1))) := by
  let q (j : Fin k) := b j ^ 2
  let t := Finset.univ.image q
  let A (x : ℝ) := ∑ j with q j = x, c j * b j ^ r
  let s := t.filter (fun x ↦ A x ≠ 0)
  let e := s.equivFin.symm
  let v : Fin s.card → ℝ := fun i ↦ (e i).val
  have hd : s.card ≤ k := by
    calc
      _ ≤ t.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hv : Function.Injective v := fun _ _ h ↦ e.injective (Subtype.ext h)
  have he (i : Fin s.card) : v i ∈ t ∧ A (v i) ≠ 0 := Finset.mem_filter.mp (e i).property
  have hm (n : ℕ) : (u (2 * n + r) : ℝ) = ∑ i, A (v i) * v i ^ n := by
    calc
      _ = ∑ j, (c j * b j ^ r) * q j ^ n := by
        rw [hc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add, pow_mul]
        unfold q
        ring
      _ = ∑ x ∈ t, ∑ j with q j = x, (c j * b j ^ r) * q j ^ n :=
        (Finset.sum_fiberwise_of_maps_to (g := q) (t := t)
          (fun _ hj ↦ Finset.mem_image_of_mem q hj) _).symm
      _ = ∑ x ∈ t, A x * x ^ n := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        unfold A
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ x ∈ s, A x * x ^ n := by
        symm
        exact Finset.sum_filter_of_ne fun x _ h hz ↦ h (by rw [hz, zero_mul])
      _ = ∑ x : s, A x.val * x.val ^ n :=
        (Finset.sum_coe_sort s (fun x ↦ A x * x ^ n)).symm
      _ = _ := (e.sum_comp (fun x ↦ A x.val * x.val ^ n)).symm
  by_cases hz : s.card = 0
  · left
    intro n
    have : IsEmpty (Fin s.card) := ⟨fun i ↦ Nat.not_lt_zero _ (i.isLt.trans_le hz.le)⟩
    simpa using hm n
  right
  have hne : (Finset.univ : Finset (Fin s.card)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v hne
  obtain ⟨p, _, hpv⟩ := Finset.mem_image.mp (he i).1
  have hpos : 0 < v i := by rw [← hpv]; exact sq_pos_of_ne_zero (hp p)
  refine ⟨s.card, fun j ↦ A (v j), v, i, hd, (he i).2, hpos, hm, ?_⟩
  intro j hj
  obtain ⟨l, _, hlv⟩ := Finset.mem_image.mp (he j).1
  have hlt : v j < v i := lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hv.ne hj)
  have hi' := (he i).2
  have hj' := (he j).2
  rw [← hpv] at hi'
  rw [← hlv] at hj'
  dsimp only
  rw [← hpv, ← hlv] at hlt ⊢
  rw [abs_of_nonneg (show 0 ≤ q l from sq_nonneg _), Nat.cast_pow]
  exact ⟨ha l p hj' hi', hg l p hlt⟩

end ArithmeticJets.RealSign
