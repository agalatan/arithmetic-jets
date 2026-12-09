-- ArithmeticJets/SkolemWindow.lean
module

public import ArithmeticJets.SignCriterion
public import ArithmeticJets.ComplexGap
public import ArithmeticJets.SignGapBound
public import ArithmeticJets.ZeroBlock

/-! # Sign gaps for the archived Skolem problem, including nonreal spectra -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.SignGap

open Polynomial ArithmeticJets.Skolem ArithmeticJets.ExplicitBounds

variable {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}

def characteristic (a : Fin k → ℤ) := (recurrenceCharPoly a).map (Rat.castHom ℂ)

def NoPositive (p : ℂ[X]) := ∀ t : ℝ, 0 < t → ¬p.IsRoot (t : ℂ)

/-- Bound on the number of consecutive samples needed to see both strict signs. -/
def signLength (k H : ℕ) := k * (2 * (4 * (2 ^ k * (1 + k * H)) ^ (k - 1))) + k

theorem characteristic_eq (a : Fin k → ℤ) :
    characteristic a = X ^ k - ∑ i : Fin k, C (a i : ℂ) * X ^ (i : ℕ) := by
  simp [characteristic, recurrenceCharPoly, Polynomial.map_sum]

theorem characteristic_monic (a : Fin k → ℤ) : (characteristic a).Monic := by
  rw [characteristic_eq]
  exact monic_X_pow_sub (degree_sum_fin_lt (fun i ↦ (a i : ℂ)))

theorem characteristic_degree (a : Fin k → ℤ) : (characteristic a).natDegree = k := by
  rw [characteristic_eq]
  apply natDegree_eq_of_degree_eq_some
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt (fun i ↦ (a i : ℂ))

theorem characteristic_root (a : Fin k → ℤ) (z : ℂ) :
    (characteristic a).IsRoot z ↔ z ^ k = ∑ i : Fin k, (a i : ℂ) * z ^ (i : ℕ) := by
  rw [characteristic_eq, Polynomial.IsRoot]
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, sub_eq_zero]

/-- Every solution in the archived coefficient order is annihilated by this polynomial. -/
theorem annihilates (h : IsLinearRecurrence a u) :
    aeval shift (characteristic a) (fun n ↦ (u n : ℂ)) = 0 := by
  funext m
  rw [characteristic_eq]
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, LinearMap.sub_apply,
    LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply,
    Pi.smul_apply, smul_eq_mul, shift_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  simpa using congrArg (Int.cast : ℤ → ℂ) (h m)

/-- The characteristic roots without multiplicities, in any order. -/
theorem enumerate_roots (hs : (recurrenceCharPoly a).Separable) :
    ∃ b : Fin k → ℂ, Function.Injective b ∧ (∀ i, (characteristic a).IsRoot (b i)) ∧
      ∀ w, (characteristic a).IsRoot w → ∃ i, b i = w := by
  classical
  have hc : (characteristic a).roots.toFinset.card = k := by
    have hsep : (characteristic a).Separable := hs.map
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, characteristic_degree]
  let e := (Finset.equivFinOfCardEq hc).symm
  let b := fun i ↦ (e i).val
  have hr (i : Fin k) : (characteristic a).IsRoot (b i) :=
    (mem_roots'.mp (Multiset.mem_toFinset.mp (e i).property)).2
  refine ⟨b, Subtype.val_injective.comp e.injective, hr, ?_⟩
  intro w hw
  obtain ⟨i, hi⟩ := e.surjective ⟨w, Multiset.mem_toFinset.mpr
    ((mem_roots (characteristic_monic a).ne_zero).mpr hw)⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Enumerate both members of the conjugate pair in the same integral spectrum. -/
theorem conjugate_gap (hs : (recurrenceCharPoly a).Separable) (ha : ∀ i, |a i| ≤ H)
    (z : ℂ) (hz : (characteristic a).IsRoot z) (hne : z ≠ star z) :
    ‖z‖ ≤ (((2 ^ k * (1 + k * H)) ^ (k - 1) : ℕ) : ℝ) * ‖z - star z‖ := by
  obtain ⟨b, hb, he, index⟩ := enumerate_roots hs
  have hr := fun i ↦ (characteristic_root a _).mp (he i)
  have hstar : (characteristic a).IsRoot (star z) := by
    rw [characteristic_root]
    simpa using congrArg (starRingEnd ℂ) ((characteristic_root a _).mp hz)
  obtain ⟨i, hi⟩ := index _ hz
  obtain ⟨j, hj⟩ := index _ hstar
  simpa only [hi, hj] using complex_gap a b ha hb hr i j (by rwa [hi, hj])

/-- An annihilating factor suffices. Unused positive roots in the input can be dropped. -/
theorem factor_window (hs : (recurrenceCharPoly a).Separable)
    (h0 : (recurrenceCharPoly a).coeff 0 ≠ 0) (ha : ∀ i, |a i| ≤ H)
    {q : ℂ[X]} (hm : q.Monic) (hd : q ∣ characteristic a) (hp : NoPositive q) :
    Window q (q.natDegree * (2 * (4 * (2 ^ k * (1 + k * H)) ^ (k - 1)))) := by
  have hex : ∀ t : ℝ, 0 ≤ t → ¬q.IsRoot (t : ℂ) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · intro he
      have hh := he.dvd hd
      rw [Complex.ofReal_zero, IsRoot, ← coeff_zero_eq_eval_zero, characteristic,
        coeff_map] at hh
      exact h0 ((Rat.castHom ℂ).injective (hh.trans (map_zero _).symm))
    exact hp t h
  apply window_of_powers hm
  intro z hz
  have hr := (mem_roots'.mp hz).2
  obtain ⟨hn, he⟩ := root_alternative hex hr
  exact ⟨hn, phase_power (by positivity) z hn
    (he.imp_right (conjugate_gap hs ha z (hr.dvd hd)))⟩

/-- If the window is nonnegative, the first k samples must all vanish. The dominating
sequence may throw away any nonpositive contribution. -/
theorem zero_of_majorant (h : IsLinearRecurrence a u)
    (h0 : (recurrenceCharPoly a).coeff 0 ≠ 0) {q : ℂ[X]} {L : ℕ} (hw : Window q L)
    (v : SeqC) (hv : aeval shift q v = 0) (m : ℕ)
    (hs : ∀ j < L + k, 0 ≤ u (m + j) ∧ (u (m + j) : ℝ) ≤ (v (m + j)).re) :
    ∀ n, u n = 0 := by
  apply zero_block h h0 m
  intro i hi
  have he := hw v hv (m + i) (by
    intro j hj
    rw [Nat.add_assoc]
    obtain ⟨hl, hr⟩ := hs (i + j) (by omega)
    exact le_trans (by exact_mod_cast hl) hr)
  obtain ⟨hl, hr⟩ := hs i (by omega)
  rw [he] at hr
  exact le_antisymm (by exact_mod_cast hr) hl

/-- Uniform oscillation holds without separability if no numerical bound is required. -/
theorem uniform_window (h0 : (recurrenceCharPoly a).coeff 0 ≠ 0)
    (hp : NoPositive (characteristic a)) :
    ∃ B : ℕ, ∀ v : ℕ → ℤ, IsLinearRecurrence a v → ∀ m : ℕ,
      (∀ j < B, 0 ≤ v (m + j)) → ∀ n, v n = 0 := by
  obtain ⟨L, hw⟩ := (window_iff (characteristic_monic a)).mpr (by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · intro he
      rw [Complex.ofReal_zero, IsRoot, ← coeff_zero_eq_eval_zero, characteristic,
        coeff_map] at he
      exact h0 ((Rat.castHom ℂ).injective (he.trans (map_zero _).symm))
    exact hp t h)
  refine ⟨L + k, fun v h m hs ↦ zero_of_majorant h h0 hw _ (annihilates h) m ?_⟩
  exact fun j hj ↦ ⟨hs j hj, by simp⟩

/-- The window length does not depend on the initial data. -/
theorem zero_of_nonnegative (h : IsLinearRecurrence a u)
    (hs : (recurrenceCharPoly a).Separable) (h0 : (recurrenceCharPoly a).coeff 0 ≠ 0)
    (ha : ∀ i, |a i| ≤ H) (hp : NoPositive (characteristic a))
    (m : ℕ) (hb : ∀ j < signLength k H, 0 ≤ u (m + j)) : ∀ n, u n = 0 := by
  have hw := factor_window hs h0 ha (characteristic_monic a) (dvd_refl _) hp
  rw [characteristic_degree] at hw
  exact zero_of_majorant h h0 hw _ (annihilates h) m fun j hj ↦ ⟨hb j hj, by simp⟩

/-- Every translated block contains both strict signs unless the solution is zero. -/
theorem both_signs (h : IsLinearRecurrence a u)
    (hs : (recurrenceCharPoly a).Separable) (h0 : (recurrenceCharPoly a).coeff 0 ≠ 0)
    (ha : ∀ i, |a i| ≤ H) (hp : NoPositive (characteristic a))
    (hu : ¬∀ n, u n = 0) (m : ℕ) :
    (∃ j < signLength k H, u (m + j) < 0) ∧ (∃ j < signLength k H, 0 < u (m + j)) := by
  constructor
  · by_contra! hh
    exact hu (zero_of_nonnegative h hs h0 ha hp m hh)
  · by_contra! hh
    have hg : IsLinearRecurrence a (fun n ↦ -u n) := by
      intro n
      simp only [h n, mul_neg, Finset.sum_neg_distrib]
    apply hu
    simpa using zero_of_nonnegative hg hs h0 ha hp m (fun j hj ↦ neg_nonneg.mpr (hh j hj))

/-- The two clauses of positivity_explicit on the no-positive-root subclass. -/
theorem positivity_explicit_no_positive (h : IsSimpleRecurrence k H a u)
    (hp : NoPositive (characteristic a)) :
    ((∀ᶠ n in Filter.atTop, 0 ≤ u n) → ∀ n, signsExplicit k H ≤ n → 0 ≤ u n) ∧
    ((∀ n ≤ signsExplicit k H, 0 ≤ u n) → ∀ n, 0 ≤ u n) := by
  have hz := zero_of_nonnegative h.1 h.2.1 h.2.2.1 h.2.2.2.1 hp
  constructor
  · intro hn n _
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hn
    exact (hz m (fun j _ ↦ hm _ (Nat.le_add_right _ _)) n).ge
  · intro hn n
    exact (hz 0 (fun j hj ↦ hn _ (by rw [zero_add]; exact hj.le.trans (window_le_signs k H)))
      n).ge

end ArithmeticJets.SignGap
