module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Computability of explicit arithmetic bounds

Both the Skolem search bound and the sharp Szpiro field constant are primitive recursive,
even when the height of the exponential tower varies with the input. These results concern
evaluation of the constants. The zero and discriminant estimates are separate assertions.
-/

@[expose] public section

namespace ArithmeticJets.ExplicitBounds

/-- Iterate exponentiation by two, starting at the supplied argument. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem primrec_tower : Primrec₂ tower := by
  have step : Primrec₂ fun (_ : ℕ × ℕ) (x : ℕ) ↦ 2 ^ x :=
    primrec_pow.comp₂ (.const 2) .right
  refine (Primrec.nat_iterate Primrec.fst Primrec.snd step).to₂.of_eq ?_
  intro h x
  change (fun n : ℕ ↦ 2 ^ n)^[h] x = tower h x
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, tower]

theorem primrec_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ (Primrec.succ.comp₂ .left) .right)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun m ↦ (n + 1) * m) ih

/-- The explicit zero search bound from the Skolem problem. -/
def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

theorem primrec_skolemExplicit : Primrec₂ skolemExplicit := by
  unfold skolemExplicit
  with_reducible repeat' first
    | exact Primrec₂.left
    | exact Primrec₂.right
    | exact Primrec₂.const _
    | apply Primrec.nat_add.comp₂
    | apply Primrec.nat_mul.comp₂
    | apply primrec_pow.comp₂
    | apply primrec_factorial.comp₂
    | apply primrec_tower.comp₂

theorem computable_skolemExplicit : Computable₂ skolemExplicit :=
  primrec_skolemExplicit.to_comp

/-- Degree-dependent constant in the sharp number-field inequality. -/
def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

/-- Reindex the sharp constant for the Szpiro field bound. -/
def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (36 * m + 40) + 72

theorem primrec_szpiroFieldSharpConst : Primrec₂ (szpiroFieldSharpConst sharpConstant) := by
  open Primrec in
    exact nat_add.comp₂ (nat_mul.comp₂ (.const 7) (primrec_tower.comp₂
      (nat_mul.comp₂ (.const 100) (nat_add.comp₂ .left (.const 1)))
      (nat_add.comp₂ .left (nat_add.comp₂ (nat_mul.comp₂ (.const 36) .right) (.const 40)))))
      (.const 72)

theorem computable_szpiroFieldSharpConst : Computable₂ (szpiroFieldSharpConst sharpConstant) :=
  primrec_szpiroFieldSharpConst.to_comp

end ArithmeticJets.ExplicitBounds
