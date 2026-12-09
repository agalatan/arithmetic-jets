module

public import ArithmeticJets.FueterDyadic

/-!
# Short determinant certificates for prime exponent boxes

A small rational witness for a truncated power congruence forces the determinant
of the witness and the odd endpoints to vanish. The witness numerator is too
large to divide a nonzero endpoint in the box.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithmeticJets.FueterPolya

/-- An odd primitive ratio whose cross differences in the q-box are below the modulus. -/
def boxCert (q k u v : ℕ) : Bool :=
  k.ble q && q.blt u && (u % 2 == 1) && (v % 2 == 1) && (Nat.gcd u v == 1) &&
    (q * (u + v)).blt (2 ^ k) && (u ^ q % (2 ^ k) == 3 * v ^ q % (2 ^ k))

theorem boxCert_sound {q k u v : ℕ} (h : boxCert q k u v = true) :
    k ≤ q ∧ q < u ∧ Odd (u : ℤ) ∧ Odd (v : ℤ) ∧ Nat.Coprime u v ∧
      q * (u + v) < 2 ^ k ∧ (2 : ℤ) ^ k ∣ (u : ℤ) ^ q - 3 * (v : ℤ) ^ q := by
  simp only [boxCert, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hk, hq, hu, hv, hg, hb, he⟩ := h
  refine ⟨hk, hq, ?_, ?_, hg, hb, ?_⟩
  · rw [Int.odd_iff]
    exact_mod_cast hu
  · rw [Int.odd_iff]
    exact_mod_cast hv
  · have hm : u ^ q ≡ 3 * v ^ q [MOD 2 ^ k] := he
    exact_mod_cast hm.symm.dvd

/-- Each row contains the modulus exponent, numerator and denominator for one
odd exponent. An empty list covers an empty interval. -/
def boxRows (q : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, u, v) :: rows => boxCert q k u v && boxRows (q + 2) rows

theorem boxRows_sound {rows : List (ℕ × ℕ × ℕ)} {n q : ℕ}
    (h : boxRows n rows = true) (hn : Odd n) (ho : Odd q)
    (hle : n ≤ q) (hlt : q < n + 2 * rows.length) :
    ∃ k u v, boxCert q k u v = true := by
  induction rows generalizing n with
  | nil => simp at hlt; omega
  | cons row rows ih =>
    obtain ⟨k, u, v⟩ := row
    rw [boxRows, Bool.and_eq_true] at h
    by_cases he : n = q
    · exact ⟨k, u, v, he ▸ h.1⟩
    rw [List.length_cons] at hlt
    obtain ⟨i, hi⟩ := hn
    obtain ⟨j, hj⟩ := ho
    exact ih h.2 ⟨i + 1, by omega⟩ (by omega) (by omega)

end ArithmeticJets.FueterPolya
