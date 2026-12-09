-- ArithmeticJets/Interpolation/Primary.lean
module

public import ArithmeticJets.Interpolation.Quotient
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Primary Smith factors on any finite set of integers

An arbitrary minimizing choice at each stage produces a sorted list of exponents.
Every such list gives an additive equivalence with the actual primary component.
-/

@[expose] public section

namespace ArithmeticJets.Interpolation

open Finset

noncomputable section

/-- A cyclic summand with specified generator and complementary subgroup. -/
theorem split_cyclic {G : Type*} [AddCommGroup G] {S T : AddSubgroup G}
    (hTS : T ≤ S) (g : G) (hg : g ∈ S) (n : ℕ) (hn : n • g = 0)
    (hind : ∀ c : ℤ, c • g ∈ T → (n : ℤ) ∣ c)
    (hgen : ∀ u ∈ S, ∃ c : ℤ, u - c • g ∈ T) :
    Nonempty (S ≃+ ZMod n × T) := by
  let v : S := ⟨g, hg⟩
  let a : ZMod n →+ S := ZMod.lift n ⟨zmultiplesHom S v, by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact Subtype.ext hn⟩
  have ha (c : ℤ) : (a (c : ZMod n)).val = c • g := by
    simp only [a, ZMod.lift_coe, zmultiplesHom_apply, AddSubgroup.coe_zsmul]
    rfl
  let b := AddSubgroup.inclusion hTS
  have hb (t : T) : (b t).val = t.val := rfl
  let F := a.coprod b
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨z, t⟩ he
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    have hh := congrArg Subtype.val he
    change (a (c : ZMod n)).val + (b t).val = (0 : G) at hh
    rw [ha, hb] at hh
    have hc : (c : ZMod n) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hind c (by rw [eq_neg_of_add_eq_zero_left hh]; exact T.neg_mem t.property)
    rw [hc] at he ⊢
    change a 0 + b t = 0 at he
    rw [map_zero, zero_add] at he
    have ht : t = 0 := Subtype.ext (congrArg Subtype.val he : (b t).val = (0 : G))
    rw [ht]
    rfl
  have hsurj : Function.Surjective F := by
    intro u
    obtain ⟨c, hc⟩ := hgen u.val u.property
    let t : T := ⟨_, hc⟩
    refine ⟨⟨c, t⟩, Subtype.ext ?_⟩
    change (a (c : ZMod n)).val + (b t).val = u.val
    rw [ha, hb]
    exact add_sub_cancel _ _
  exact ⟨(AddEquiv.ofBijective F ⟨hinj, hsurj⟩).symm⟩

variable {A B : Finset ℤ} {m p : ℕ} {x : ℤ} {l : List ℕ}

/-- The new factor splits over the integers, even in the presence of other primes. -/
theorem pivot_split [Fact p.Prime] (hB : B ⊆ A) (h : Pivot p m A B x) :
    Nonempty (stage p m A B ≃+ ZMod (p ^ cost p m B x) × stage p m A (insert x B)) := by
  refine split_cyclic (stage_step p m A B x) _ (generator_mem h) _ (generator_killed h) ?_ ?_
  · intro c hc
    rw [Nat.cast_pow]
    exact pivot_exact hB h c hc.2
  · rintro _ ⟨ht, f, rfl, hf⟩
    obtain ⟨c, hc⟩ := pivot_divides hB h f hf ht
    refine ⟨c, ?_, f - c • generator h, by rw [map_sub, map_zsmul], ?_⟩
    · exact AddSubgroup.sub_mem _ ht (AddSubgroup.zsmul_mem _ (generator_mem h).1 c)
    · intro z hz
      change f.val z - c * (generator h).val z = 0
      rcases mem_insert.mp hz with rfl | hz
      · rw [hc, mul_comm, sub_self]
      · rw [hf z hz, generator_zero h z hz, mul_zero, sub_zero]

/-- A record of a full greedy run. Ties are arbitrary. -/
inductive Greedy (p m : ℕ) (A : Finset ℤ) : Finset ℤ → List ℕ → Prop
  | done {B : Finset ℤ} (h : A ⊆ B) : Greedy p m A B []
  | next {B : Finset ℤ} {x : ℤ} {l : List ℕ} (h : Pivot p m A B x)
      (tail : Greedy p m A (insert x B) l) :
      Greedy p m A B (cost p m B x :: l)

theorem greedy_exists (p m : ℕ) (A B : Finset ℤ) : ∃ l, Greedy p m A B l := by
  by_cases h : A ⊆ B
  · exact ⟨[], .done h⟩
  obtain ⟨x, hx⟩ := pivot_exists p m (sdiff_nonempty.mpr h)
  obtain ⟨l, hl⟩ := greedy_exists p m A (insert x B)
  exact ⟨_, .next hx hl⟩
termination_by (A \ B).card
decreasing_by
  have hmem := mem_sdiff.mpr ⟨hx.1, hx.2.1⟩
  rw [sdiff_insert, card_erase_of_mem hmem]
  have := card_pos.mpr (show (A \ B).Nonempty from ⟨x, hmem⟩)
  omega

theorem greedy_length (h : Greedy p m A B l) : l.length = (A \ B).card := by
  induction h with
  | done h => rw [sdiff_eq_empty_iff_subset.mpr h, card_empty, List.length_nil]
  | @next s z l hz _ ih =>
    have hmem := mem_sdiff.mpr ⟨hz.1, hz.2.1⟩
    rw [List.length_cons, ih, sdiff_insert, card_erase_of_mem hmem]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨_, hmem⟩)

/-- A lower bound on all available costs persists throughout the run. -/
theorem greedy_lower (h : Greedy p m A B l) {d : ℕ}
    (hd : ∀ z ∈ A, z ∉ B → d ≤ cost p m B z) : ∀ e ∈ l, d ≤ e := by
  induction h with
  | done => simp
  | @next s z l hz _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hd z hz.1 hz.2.1
    · apply ih _ e he
      intro u hu hn
      exact (hd u hu (fun hs ↦ hn (mem_insert_of_mem hs))).trans (cost_insert p m hz.2.1 u)

theorem greedy_sorted (h : Greedy p m A B l) : l.Pairwise (· ≤ ·) := by
  induction h with
  | done => simp
  | next hz ht ih =>
    refine List.pairwise_cons.mpr ⟨greedy_lower ht ?_, ih⟩
    intro u hu hn
    exact (hz.2.2 u hu (fun hs ↦ hn (mem_insert_of_mem hs))).trans (cost_insert p m hz.2.1 u)

/-- One cyclic group per site. An exponent of zero contributes the trivial group. -/
abbrev Blocks (p : ℕ) (l : List ℕ) := (i : Fin l.length) → ZMod (p ^ l.get i)

def blocks_cons (p e : ℕ) (l : List ℕ) : Blocks p (e :: l) ≃+ ZMod (p ^ e) × Blocks p l where
  toEquiv := (Fin.consEquiv (fun i ↦ ZMod (p ^ (e :: l).get i))).symm
  map_add' _ _ := rfl

theorem blocks_card (p : ℕ) (l : List ℕ) : Nat.card (Blocks p l) = p ^ l.sum := by
  induction l with
  | nil => simp [Blocks]
  | cons e l ih =>
    rw [Nat.card_congr (blocks_cons p e l).toEquiv, Nat.card_prod, Nat.card_zmod, ih,
      List.sum_cons, pow_add]

theorem stage_decomposition [Fact p.Prime] (h : Greedy p m A B l) (hB : B ⊆ A) :
    Nonempty (stage p m A B ≃+ Blocks p l) := by
  induction h with
  | @done s hs =>
    have : Subsingleton (stage p m A s) :=
      ⟨fun u v ↦ Subtype.ext ((stage_last p m A hs _ u.property).trans
        (stage_last p m A hs _ v.property).symm)⟩
    let := uniqueOfSubsingleton (0 : stage p m A s)
    have : Subsingleton (Blocks p []) := ⟨fun u v ↦ funext fun i ↦ Fin.elim0 i⟩
    let := uniqueOfSubsingleton (0 : Blocks p [])
    exact ⟨AddEquiv.ofUnique⟩
  | @next s z l hz _ ih =>
    obtain ⟨e⟩ := pivot_split hB hz
    obtain ⟨e'⟩ := ih (insert_subset hz.1 hB)
    exact ⟨(e.trans ((AddEquiv.refl _).prodCongr e')).trans (blocks_cons _ _ _).symm⟩

/-- Primary classification for every greedy order on an arbitrary finite configuration. -/
theorem primary_smith [Fact p.Prime] (h : Greedy p m A ∅ l) :
    Nonempty (AddCommGroup.primaryComponent (Obstruction m A) p ≃+ Blocks p l) := by
  rw [← stage_empty]
  exact stage_decomposition h (empty_subset _)

/-- The resulting product contains all p-primary obstructions, with multiplicity. -/
theorem primary_card [Fact p.Prime] (h : Greedy p m A ∅ l) :
    Nat.card (AddCommGroup.primaryComponent (Obstruction m A) p) = p ^ l.sum := by
  obtain ⟨e⟩ := primary_smith h
  exact (Nat.card_congr e.toEquiv).trans (blocks_card p l)

end

end ArithmeticJets.Interpolation
