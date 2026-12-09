module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.Tactic.Linarith

/-!
# Sharp Mordell via the infimum of disc bounds

The two directions of the disc comparison supply a lower bound and a witness,
respectively. Completeness makes the local constants uniform for fixed genus and
degree. Splitting identifies the degree even in predicates that omit it.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture
open Arithmetic.SmoothCurve Arithmetic.MilnorWood Module NumberField

/-- On each family the admissible heights form a nonempty set bounded below.
The comparison constants are uniform on the family. -/
theorem disc_sandwich (lo : WeilOfDiscs) (hi : DiscsOfWeil)
    (Φ : WeilFamily) (g m : ℕ) (hg : 2 < 2 * g + m) :
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : ℝ),
      P.C.genus = g → Φ.HasHeight Φ.s Φ.r Φ.k m P w →
      IsGLB {t | P.DiscLe t} (discHeight F P) ∧ |discHeight F P - w| ≤ c := by
  obtain ⟨a, ha⟩ := lo g m hg Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k
    Φ.ample Φ.pos Φ.presentation
  obtain ⟨b, hb⟩ := hi g m hg Φ.toPointedFamily Φ.ν Φ.ν' Φ.s Φ.r Φ.k
    Φ.ample Φ.pos Φ.presentation
  refine ⟨max a b, ?_⟩
  intro F _ _ P w hP hw
  have hn : w + b ∈ {t | P.DiscLe t} := hb F P w hP hw
  have hl : w - a ∈ lowerBounds {t | P.DiscLe t} :=
    fun t ht ↦ sub_le_iff_le_add.mpr (ha F P w hP hw t ht)
  have hglb : IsGLB {t | P.DiscLe t} (discHeight F P) :=
    isGLB_csInf ⟨w + b, hn⟩ ⟨w - a, hl⟩
  refine ⟨hglb, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hglb.2 hl, le_max_left a b]
  · linarith only [hglb.1 hn, le_max_right a b]

/-- Every hyperbolic pair has a presentation, so no empty-set convention is needed. -/
theorem least_of_comparisons (cover : Complete) (lo : WeilOfDiscs) (hi : DiscsOfWeil) :
    Least := by
  intro F _ _ P hP
  obtain ⟨_, Φ, hc⟩ := cover _ _ hP
  obtain ⟨i, w, hw⟩ := hc F P rfl rfl
  obtain ⟨_, h⟩ := disc_sandwich lo hi (Φ i) _ _ hP
  exact (h F P w rfl hw).1

/-- The infimum gives a psi height on every Weil family, even without completeness. -/
theorem disc_is_psi (lo : WeilOfDiscs) (hi : DiscsOfWeil) : DiscIsPsi := by
  intro g n hn hg Φ
  obtain ⟨c, h⟩ := disc_sandwich lo hi Φ g (n - 1) (by omega)
  exact ⟨c, fun F _ _ P w hP hw ↦ (h F P w hP hw).2⟩

/-- Comparing through one common height removes the choice of presentation. -/
theorem comparable_of_disc (hd : DiscIsPsi) : Comparable := by
  intro Φ Ψ g m hg
  have h := hd g (m + 1) (by omega) (by omega)
  obtain ⟨a, ha⟩ := h Φ
  obtain ⟨b, hb⟩ := h Ψ
  refine ⟨a + b, ?_⟩
  intro F _ _ P w v hP hw hv
  linarith only [(abs_le.mp (ha F P w hP hw)).1, (abs_le.mp (hb F P v hP hv)).2]

/-- A height witness supplies a splitting. Its size must equal the degree. -/
theorem degree_of_height (split : SplittingProperties) {F : Type} [Field F] [NumberField F]
    {P : Pair F} {Φ : WeilFamily} {m : ℕ} {w : ℝ}
    (hw : Φ.HasHeight Φ.s Φ.r Φ.k m P w) : P.degree = m := by
  obtain ⟨E, _, _, _, σ, _⟩ := hw
  exact ((split F P E).1 m σ).symm

/-- One finite cover suffices to make the difference of two psi heights uniformly bounded. -/
theorem bounded_difference (cover : Complete) {g n : ℕ} (hn : 1 ≤ n) (hg : 3 < 2 * g + n)
    {h h' : PairFunction} (hh : IsHeightOfPsi g n h) (hh' : IsHeightOfPsi g n h') :
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = g → P.degree = n - 1 → |h F P - h' F P| ≤ c := by
  obtain ⟨N, Φ, hc⟩ := cover g (n - 1) (by omega)
  choose a ha using fun i ↦ hh (Φ i)
  choose b hb using fun i ↦ hh' (Φ i)
  obtain ⟨c, hbound⟩ := (Set.finite_range fun i : Fin N ↦ a i + b i).bddAbove
  refine ⟨c, ?_⟩
  intro F _ _ P hP hm
  obtain ⟨i, w, hw⟩ := hc F P hP hm
  exact (abs_sub_le (h F P) w (h' F P)).trans <|
    (add_le_add (ha i F P w hP hw) (by rw [abs_sub_comm]; exact hb i F P w hP hw)).trans
      (hbound (Set.mem_range_self i))

/-- The degree check is essential for the reverse implication, where the predicate
quantifies over height witnesses without explicitly restricting the degree. -/
theorem psi_exists (cover : Complete) (split : SplittingProperties) (hd : DiscIsPsi) :
    PsiExists := by
  intro g n hn hg
  have hh := hd g n hn hg
  refine ⟨discHeight, hh, fun h ↦ ⟨fun h' ↦ bounded_difference cover hn hg h' hh, ?_⟩⟩
  rintro ⟨c, hc⟩ Φ
  obtain ⟨b, hb⟩ := hh Φ
  refine ⟨c + b, ?_⟩
  intro F _ _ P w hP hw
  exact (abs_sub_le _ (discHeight F P) _).trans
    (add_le_add (hc F P hP (degree_of_height split (Φ := Φ) hw)) (hb F P w hP hw))

/-- A single presenting family also gives a height for all Weil families. -/
theorem psi_of_one (split : SplittingProperties) (cmp : Comparable) : PsiOfOne := by
  intro g n hn hg h hh Φ
  obtain ⟨Ψ, ν, ν', s, r, k, c, amp, _, pos, pres, close⟩ := hh
  let Ξ : WeilFamily := ⟨Ψ, ν, ν', s, r, k, amp, pos, pres⟩
  obtain ⟨a, ha⟩ := cmp Φ Ξ g (n - 1) (by omega)
  obtain ⟨b, hb⟩ := cmp Ξ Φ g (n - 1) (by omega)
  refine ⟨c + max a b, ?_⟩
  intro F _ _ P w hP hw
  obtain ⟨v, hv, hclose⟩ := close F P hP (degree_of_height split (Φ := Φ) hw)
  refine (abs_sub_le _ v _).trans (add_le_add hclose (abs_le.mpr ⟨?_, ?_⟩))
  · linarith only [ha F P w v hP hw hv, le_max_left a b]
  · linarith only [hb F P v w hP hv hw, le_max_right a b]

/-- The conductor is nonnegative, including when a finite sum has empty support. -/
theorem conductor_nonneg {F : Type} [Field F] [NumberField F] (P : Pair F) :
    0 ≤ P.conductor := by
  unfold Pair.conductor
  refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · rw [finsum_mem_def]
    exact finsum_nonneg fun l ↦ Set.indicator_nonneg (fun _ _ ↦ Real.log_natCast_nonneg _) l
  · rw [Real.log_abs]
    exact Real.log_intCast_nonneg _

/-- An admissible disc bound controls the infimum, without assuming it is attained. -/
theorem sharp_disc {G : ℕ → ℕ} (least : Least) (hm : DiscMordell G) : SharpMordellDisc G := by
  intro s F _ _ P hr hg hs
  exact (least F P hg).1 (hm s F P hr hs)

/-- Preserve the constant when moving from the diagonal exponent to a larger one. -/
theorem explicit_of_disc {G : ℕ → ℕ} (hd : DiscIsPsi) (hm : SharpMordellDisc G) :
    SharpMordellExplicit G := by
  intro g n hn hg
  refine ⟨hd g n hn hg, ?_⟩
  intro r s ε hrs hs hε F _ _ hr P hP hm'
  have he : 1 / ((s : ℝ) + 1) ≤ ε := (div_le_iff₀ (by positivity)).mpr hε
  refine (hm s F P (hr.trans hrs) (by omega) (by omega)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl he) (conductor_nonneg P)) le_rfl

/-- Fixed genus and degree require only one additive constant for all field degrees. -/
theorem all_with_of_disc {G : ℕ → ℕ} (cover : Complete) (hd : DiscIsPsi)
    (hm : SharpMordellDisc G) : SharpMordellAllWith G := by
  intro g n hn hg h hh
  obtain ⟨c, hc⟩ := bounded_difference cover hn hg hh (hd g n hn hg)
  refine ⟨c, ?_⟩
  intro s F _ _ hr hs P hP hm'
  have h₁ := (abs_le.mp (hc F P hP hm')).2
  have h₂ := hm s F P hr (by omega) (by omega)
  exact (sub_le_iff_le_add'.mp h₁).trans (add_le_add h₂ le_rfl)

/-- Take a single sufficiently large diagonal index for each fixed epsilon and degree. -/
theorem all_of_all_with {G : ℕ → ℕ} (ha : SharpMordellAllWith G) : SharpMordellAll := by
  intro g n r hn _ hg ε hε h hh
  obtain ⟨c, hc⟩ := ha g n hn hg h hh
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let s := max k (max r (g + n))
  have hks : k ≤ s := le_max_left _ _
  have hrs : r ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hgs : g + n ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have he : 1 / ((s : ℝ) + 1) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hks) le_rfl)).trans hk.le
  refine ⟨G s + c, ?_⟩
  intro F _ _ hr P hP hm
  refine (hc s F (hr.trans hrs) (by omega) P hP hm).trans ?_
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl he) (conductor_nonneg P)) le_rfl

/-- The two genus ranges use the same monotonicity of the canonical evaluation bound. -/
theorem divisor_forms_mono {g n d : ℕ} {ε a b : ℝ} (h : DivisorFormsAt g n d ε a)
    (hab : a ≤ b) : DivisorFormsAt g n d ε b := by
  intro F E _ _ _ _ _ P σ S hr hP hS m hm t f x f' x' ht hi hf hs
  refine (h F E P σ S hr hP hS m hm t f x f' x' ht hi hf hs).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hab) (by positivity)

end SharpMordellConjecture
