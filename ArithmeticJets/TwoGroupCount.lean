module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.Minimal

/-!
# Counting subgroups in finite 2-groups

The index-two subgroups bound the size of a minimal generating set. A coset action
with a distinguished label then counts subgroups of each fixed positive index.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArithmeticJets.TwoGroup

/-- Each generator in a suitable finite generating set has a sign character
that is trivial on all the other generators. -/
theorem exists_separating_generators {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ x : S, ∃ χ : G →* ℤˣ, χ x ≠ 1 ∧ ∀ y : S, y ≠ x → χ y = 1 := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT
    (fun s : Finset G ↦ Subgroup.closure (s : Set G) = ⊤)
    ⟨Finset.univ, by rw [Finset.coe_univ, Subgroup.closure_univ]⟩
  refine ⟨S, hS.prop, fun x ↦ ?_⟩
  have hproper : Subgroup.closure (S.erase x.val : Set G) ≠ ⊤ :=
    fun ht ↦ hS.not_lt ht (Finset.erase_ssubset x.property)
  obtain ⟨H, hH, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hproper
  have hi : H.index = 2 := hG.isCoatom_iff_index_eq_prime.mp hH
  have hmem {y : G} (hy : y ∈ S) (hne : y ≠ x.val) : y ∈ H :=
    hle (Subgroup.subset_closure (Finset.mem_erase.mpr ⟨hne, hy⟩))
  have hx : x.val ∉ H := by
    intro hm
    apply hH.1
    apply top_unique
    rw [← hS.prop]
    refine (Subgroup.closure_le H).mpr fun y hy ↦ ?_
    by_cases he : y = x.val
    · exact he.symm ▸ hm
    · exact hmem hy he
  let χ : G →* ℤˣ :=
    { toFun := fun g ↦ if g ∈ H then 1 else -1
      map_one' := ite_eq_left H.one_mem
      map_mul' := by
        intro a b
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
          simp [Subgroup.mul_mem_iff_of_index_two hi, ha, hb] }
  refine ⟨χ, ?_, fun y hy ↦ ?_⟩
  · change (if x.val ∈ H then (1 : ℤˣ) else -1) ≠ 1
    rw [ite_eq_right hx]
    intro he
    have hu : (-1 : ℤ) = 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) he
    omega
  · exact ite_eq_left (hmem y.property fun he ↦ hy (Subtype.ext he))

/-- Distinct subsets of the separating signs give distinct product characters. -/
theorem pow_card_le_characters {G : Type*} [Group G] [Finite G] (S : Finset G)
    (h : ∀ x : S, ∃ χ : G →* ℤˣ, χ x ≠ 1 ∧ ∀ y : S, y ≠ x → χ y = 1) :
    2 ^ S.card ≤ Nat.card (G →* ℤˣ) := by
  classical
  choose χ hne htriv using h
  let code (T : Finset S) := ∏ x ∈ T, χ x
  have test (T : Finset S) (x : S) : x ∈ T ↔ code T x ≠ 1 := by
    unfold code
    rw [MonoidHom.finsetProd_apply]
    by_cases hx : x ∈ T
    · rw [Finset.prod_eq_single_of_mem x hx (fun y _ hy ↦ htriv y x (Ne.symm hy))]
      exact iff_of_true hx (hne x)
    · rw [Finset.prod_eq_one (fun y hy ↦ htriv y x (by rintro rfl; contradiction))]
      simp [hx]
  have hi : Function.Injective code := by
    intro T U he
    ext x
    rw [test T, test U, he]
  have : Finite (G →* ℤˣ) :=
    Finite.of_injective (fun f : G →* ℤˣ ↦ (f : G → ℤˣ)) DFunLike.coe_injective
  refine le_trans ?_ (Nat.card_le_card_of_injective code hi)
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_coe]

/-- An index-two subgroup can occur as the kernel of at most one sign character. -/
theorem card_characters_le {G : Type*} [Group G] [Finite G] :
    Nat.card (G →* ℤˣ) ≤ Nat.card {H : Subgroup G // H.index = 2} + 1 := by
  classical
  have hidx (χ : G →* ℤˣ) (hχ : χ ≠ 1) : χ.ker.index = 2 := by
    obtain ⟨g, hg⟩ := not_forall.mp (show ¬ ∀ g, χ g = 1 from
      fun h ↦ hχ (MonoidHom.ext h))
    have hsurj : Function.Surjective χ := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one χ⟩
      · exact ⟨g, (Int.units_eq_one_or _).resolve_left hg⟩
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  let f : (G →* ℤˣ) → Option {H : Subgroup G // H.index = 2} :=
    fun χ ↦ if hχ : χ = 1 then none else some ⟨χ.ker, hidx χ hχ⟩
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  rw [← Finite.card_option]
  apply Nat.card_le_card_of_injective f
  intro χ ψ he
  unfold f at he
  split_ifs at he with hχ hψ
  · exact hχ.trans hψ.symm
  have hk : χ.ker = ψ.ker := congrArg Subtype.val (Option.some.inj he)
  apply MonoidHom.ext
  intro g
  have hg : χ g = 1 ↔ ψ g = 1 := by rw [← MonoidHom.mem_ker, hk, MonoidHom.mem_ker]
  by_cases h : χ g = 1
  · exact h.trans (hg.mp h).symm
  · exact ((Int.units_eq_one_or _).resolve_left h).trans
      ((Int.units_eq_one_or _).resolve_left (mt hg.mpr h)).symm

/-- Label each coset action so that the identity coset has label zero.
The permutations assigned to generators then determine the subgroup as its stabilizer. -/
theorem index_count_of_generators {G : Type*} [Group G] [Finite G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (d : ℕ) (hd : 0 < d) :
    Nat.card {H : Subgroup G // H.index = d} ≤ (Nat.factorial d) ^ S.card := by
  classical
  let T := {H : Subgroup G // H.index = d}
  let j : Fin d := ⟨0, hd⟩
  have label (H : T) : ∃ e : (G ⧸ H.val) ≃ Fin d, e ((1 : G) : G ⧸ H.val) = j := by
    let : Fintype (G ⧸ H.val) := Fintype.ofFinite _
    have hc : Fintype.card (G ⧸ H.val) = d := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
      exact H.property
    let u := Fintype.equivFinOfCardEq hc
    exact ⟨u.trans (Equiv.swap (u (1 : G)) j), Equiv.swap_apply_left _ _⟩
  let e (H : T) := (label H).choose
  have he (H : T) : e H (1 : G) = j := (label H).choose_spec
  let ρ (H : T) : G →* Equiv.Perm (Fin d) :=
    (e H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H.val))
  have hfix (H : T) (g : G) : ρ H g j = j ↔ g ∈ H.val := by
    change e H (g • (e H).symm j) = j ↔ g ∈ H.val
    rw [← he H, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
      ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
  let code (H : T) (s : S) := ρ H s.val
  have hinj : Function.Injective code := by
    intro H J h
    have hr : ρ H = ρ J :=
      MonoidHom.eq_of_eqOn_dense hS fun g hg ↦ congrFun h ⟨g, hg⟩
    apply Subtype.ext
    ext g
    rw [← hfix H, ← hfix J, hr]
  refine (Nat.card_le_card_of_injective code hinj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_coe]

/-- A finite 2-group has a generating set whose subsets inject into the trivial
character together with the subgroups of index two. -/
theorem exists_generators_card_le {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      2 ^ S.card ≤ Nat.card {H : Subgroup G // H.index = 2} + 1 := by
  obtain ⟨S, hS, hχ⟩ := exists_separating_generators hG
  exact ⟨S, hS, (pow_card_le_characters S hχ).trans card_characters_le⟩

/-- An upper bound for the quadratic quotients controls the subgroup count at every
positive index. The extra trivial character does not cost another generator for positive n. -/
theorem index_count_le {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    {n : ℕ} (hn : 0 < n) (hq : Nat.card {H : Subgroup G // H.index = 2} ≤ 2 ^ n)
    (d : ℕ) (hd : 0 < d) :
    Nat.card {H : Subgroup G // H.index = d} ≤ d.factorial ^ n := by
  obtain ⟨S, hS, hs⟩ := exists_generators_card_le hG
  have hc : S.card ≤ n := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by omega : 0 < 2) (show n + 1 ≤ S.card from h)
    have hl := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ n from hn)
    rw [pow_succ] at hu
    omega
  exact (index_count_of_generators S hS d hd).trans
    (Nat.pow_le_pow_right (Nat.factorial_pos d) hc)

end ArithmeticJets.TwoGroup
