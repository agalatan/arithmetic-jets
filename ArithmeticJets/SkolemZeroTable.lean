module

public import ArithmeticJets.SkolemPeriod
public import Mathlib.Computability.RE

/-!
# Finite descriptions of eventually periodic zero sets

The cutoff is strict in `ZerosPeriodicFrom`. Search through the cutoff inclusively,
then use the next full period to choose the first representative of each zero class.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

/-- Finite exceptions and pairs of the form (first index, period). -/
def zeroTable (f : ℕ → ℤ) (B L : ℕ) : List ℕ × List (ℕ × ℕ) :=
  ((List.range (B + 1)).filter fun k ↦ f k = 0,
    ((List.range L).filter fun r ↦ f (B + 1 + r) = 0).map fun r ↦ (B + 1 + r, L))

/-- The progressions cover exactly the zeros strictly after the cutoff. -/
theorem zeroTable_spec {f : ℕ → ℤ} {B L : ℕ} (hL : 0 < L) (hp : ZerosPeriodicFrom f L B)
    (k : ℕ) :
    f k = 0 ↔ k ∈ (zeroTable f B L).1 ∨ ∃ p ∈ (zeroTable f B L).2,
      p.1 ≤ k ∧ k % p.2 = p.1 % p.2 := by
  simp only [zeroTable, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
  constructor
  · intro hk
    by_cases h : k < B + 1
    · exact .inl ⟨h, hk⟩
    let r := (k - (B + 1)) % L
    have hr : r < L := Nat.mod_lt _ hL
    have hle : B + 1 + r ≤ k := by
      have := Nat.mod_le (k - (B + 1)) L
      omega
    have he : k % L = (B + 1 + r) % L := by
      dsimp [r]
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega)]
    have hz := (hp k (B + 1 + r) (by omega) (by omega) he).mp hk
    exact .inr ⟨_, ⟨r, ⟨hr, hz⟩, rfl⟩, hle, he⟩
  · rintro (⟨_, hk⟩ | ⟨_, ⟨r, ⟨_, hr⟩, rfl⟩, hle, he⟩)
    · exact hk
    · change B + 1 + r ≤ k at hle
      exact (hp k (B + 1 + r) (by omega) (by omega) he).mpr hr

/-- The finite code is primitive recursive in the input of a primitive recursive family. -/
theorem primrec_zeroTable {α : Type} [Primcodable α] {f : α → ℕ → ℤ} {B L : α → ℕ}
    (hf : Primrec₂ f) (hB : Primrec B) (hL : Primrec L) :
    Primrec fun a ↦ zeroTable (f a) (B a) (L a) := by
  have hs := Primrec.nat_add.comp hB (Primrec.const 1)
  have he : PrimrecRel fun k a ↦ f a k = 0 :=
    Primrec.eq.comp₂ (hf.comp₂ .right .left) (.const 0)
  have ht : PrimrecRel fun r a ↦ f a (B a + 1 + r) = 0 :=
    he.comp₂ (Primrec.nat_add.comp₂ (hs.comp₂ .right) .left) .right
  exact (he.listFilter.comp (Primrec.list_range.comp hs) .id).pair
    ((ht.listFilter.comp (Primrec.list_range.comp hL) .id).list_map
      (Primrec₂.pair.comp₂ (Primrec.nat_add.comp₂ (hs.comp₂ .left) .right) (hL.comp₂ .left)))

end ArithmeticJets.ExplicitBounds
