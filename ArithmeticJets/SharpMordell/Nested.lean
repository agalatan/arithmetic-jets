module

public import ArithmeticJets.SharpMordell.Defs
public import Mathlib.Order.Iterate

/-!
# Effective constants for the Sharp Mordell specification

A jump evaluates the previous bound a computably determined number of times.
The iteration count is positive, so every jump preserves the base lower bound.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpMordellConjecture

open Arithmetic.MilnorWood Arithmetic.VojtaInequality.EffectiveForm

/-- A computable iteration count suffices even for non-primitive-recursive steps. -/
theorem computable_iterated_bound {G k : ℕ → ℕ} (hG : Computable G) (hk : Computable k) :
    Computable fun b ↦ G^[k b] b := by
  have step : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) ↦ G p.2 :=
    (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec hk Computable.id step).of_eq ?_
  intro b
  induction k b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg G ih

/-- The diagonal bounds in both ring statements are computable at every fixed depth. -/
theorem nested_computable (n : ℕ) : Computable (nestedBound n) := by
  induction n with
  | zero =>
    exact computable₂_ack.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) .id) (.const 21)).to_comp
      (Primrec.nat_add.comp .id (.const 5)).to_comp
  | succ n ih =>
    unfold nestedBound
    rw [Function.iterate_succ_apply']
    exact computable_iterated_bound ih (computable_iterated_bound ih (.const 99))

/-- The Ackermann bound used for the disc inequality fits every nested bound. -/
theorem ack_le_nested (n s : ℕ) : ack 19 (s + 5) ≤ nestedBound n s := by
  induction n generalizing s with
  | zero =>
    change ack 19 (s + 5) ≤ ack (4 * s + 21) (s + 5)
    exact ack_mono_left _ (by omega)
  | succ n ih =>
    let G := nestedBound n
    have grow (x : ℕ) : x < G x :=
      lt_of_lt_of_le ((Nat.lt_add_of_pos_right (by omega : 0 < 5)).trans
        (lt_ack_right 19 (x + 5))) (ih x)
    have hG : id ≤ G := fun x ↦ (grow x).le
    have count : 1 ≤ G^[99] s := by
      rw [Function.iterate_succ_apply' G 98 s]
      exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (grow _))
    unfold nestedBound
    rw [Function.iterate_succ_apply']
    exact (ih s).trans (Function.monotone_iterate_of_id_le hG count s)

end SharpMordellConjecture
