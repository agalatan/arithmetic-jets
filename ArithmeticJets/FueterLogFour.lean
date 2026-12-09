module

public import ArithmeticJets.FueterDyadic
public import ArithmeticJets.FueterThree

/-!
# A uniform height bound with constant log 4

The coefficient three forces a larger first gap. The next two powers in
the box control the second gap unless its endpoints tie in absolute value.
In that case parity gives an exponential lower bound.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- If the second pair reaches the maximum, its coefficient gives a factor of three. -/
theorem second_dominates_four {n : ℕ} (hn : Odd n) {a b c d : ℤ} (hdb : d ≠ b)
    (he : a ^ n - c ^ n = 3 * (d ^ n - b ^ n))
    (hm : max |a| |c| ≤ max |b| |d|) :
    let m := max |b| |d|
    m ^ n < 4 * (m - 1) ^ n := by
  dsimp only
  have hp := power_gap hn hdb
  dsimp only at hp
  rw [max_comm |d|] at hp
  have hu := power_span hn ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)] at hu
  have hm0 : 0 < max |b| |d| := by
    simp only [abs_eq_max_neg]
    omega
  have hpos := hn.pow_pos_iff.mpr hm0
  linarith

end ArithmeticJets.FueterPolya
