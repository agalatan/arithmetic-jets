-- ArithmeticJets/OrderTwoAlgorithm.lean
module

public import ArithmeticJets.PrimrecInt
public import Mathlib.Computability.Partrec

/-! # Integer comparisons for global and eventual nonnegativity -/

@[expose] public section
namespace ArithmeticJets.OrderTwo

/-- Sign of k + u √D for D ≥ 0, with signs checked before squaring. -/
def surd (D k u : ℤ) : Bool :=
  ((if 0 ≤ k then true else false) &&
    ((if 0 ≤ u then true else false) || (if D * u * u ≤ k * k then true else false))) ||
  ((if 0 ≤ u then true else false) && (if k * k ≤ D * u * u then true else false))

/-- Check the two initial values of one parity subsequence. -/
def lane (late : Bool) (t D u v : ℤ) : Bool :=
  let k := 2 * v - t * u
  ((if 0 ≤ u then true else false) && surd D k u) || (late && !surd D (-k) (-u))

/-- For nonreal roots only the zero solution qualifies. Otherwise test both parities. -/
def test (late : Bool) (a b u v : ℤ) : Bool :=
  if b ^ 2 + 4 * a < 0 then
    (if u = 0 then true else false) && (if v = 0 then true else false)
  else
    let t := b ^ 2 + 2 * a
    let D := t ^ 2 - 4 * a ^ 2
    let w := a * u + b * v
    let z := a * v + b * w
    lane late t D u w && lane late t D v z

/-- For order one, replace xₙ₊₁ = c xₙ by xₙ₊₂ = c² xₙ. -/
def algorithm (late : Bool) (p : List ℤ × List ℤ) : Bool :=
  let c := p.1.getD 0 0
  let u := p.2.getD 0 0
  if p.1.length = 0 then true
  else if p.1.length = 1 then test late (c * c) 0 u (c * u)
  else test late c (p.1.getD 1 0) u (p.2.getD 1 0)

open Primrec ArithmeticJets.ExplicitBounds

variable {α : Type*} [Primcodable α] {a b u v : α → ℤ}

theorem int_neg_primrec : Primrec ((-·) : ℤ → ℤ) := by
  refine (primrec_int_mul.comp (.const (-1)) .id).of_eq ?_
  intro n
  simp

theorem int_sub_primrec : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp fst (int_neg_primrec.comp snd)).to₂.of_eq
    fun x y ↦ (sub_eq_add_neg x y).symm

theorem int_le_primrec (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x ↦ a x ≤ b x := by
  refine (Primrec.eq.comp (primrec_int_toNat.comp (int_sub_primrec.comp ha hb))
    (.const 0)).of_eq ?_
  intro x
  omega

theorem surd_primrec {D k : α → ℤ} (hD : Primrec D) (hk : Primrec k) (hu : Primrec u) :
    Primrec fun x ↦ surd (D x) (k x) (u x) := by
  have hd := primrec_int_mul.comp (primrec_int_mul.comp hD hu) hu
  have hs := primrec_int_mul.comp hk hk
  have nn := Primrec.ite (int_le_primrec (.const 0) hu) (.const true) (.const false)
  exact Primrec.or.comp
    (Primrec.and.comp (Primrec.ite (int_le_primrec (.const 0) hk) (.const true) (.const false))
      (Primrec.or.comp nn (Primrec.ite (int_le_primrec hd hs) (.const true) (.const false))))
    (Primrec.and.comp nn (Primrec.ite (int_le_primrec hs hd) (.const true) (.const false)))

theorem lane_primrec (late : Bool) {t D : α → ℤ} (ht : Primrec t) (hD : Primrec D)
    (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x ↦ lane late (t x) (D x) (u x) (v x) := by
  have hk := int_sub_primrec.comp (primrec_int_mul.comp (.const 2) hv)
    (primrec_int_mul.comp ht hu)
  exact Primrec.or.comp
    (Primrec.and.comp (Primrec.ite (int_le_primrec (.const 0) hu) (.const true) (.const false))
      (surd_primrec hD hk hu))
    (Primrec.and.comp (.const late)
      (Primrec.not.comp (surd_primrec hD (int_neg_primrec.comp hk) (int_neg_primrec.comp hu))))

theorem test_primrec (late : Bool) (ha : Primrec a) (hb : Primrec b)
    (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x ↦ test late (a x) (b x) (u x) (v x) := by
  have sq {f : α → ℤ} (hf : Primrec f) : Primrec fun x ↦ f x ^ 2 :=
    (primrec_int_mul.comp hf hf).of_eq fun _ ↦ (sq _).symm
  have hd := primrec_int_add.comp (sq hb) (primrec_int_mul.comp (.const 4) ha)
  have hn : PrimrecPred fun x ↦ b x ^ 2 + 4 * a x < 0 :=
    (int_le_primrec (.const 0) hd).not.of_eq fun _ ↦ not_le
  have ht := primrec_int_add.comp (sq hb) (primrec_int_mul.comp (.const 2) ha)
  have hD := int_sub_primrec.comp (sq ht) (primrec_int_mul.comp (.const 4) (sq ha))
  have hw := primrec_int_add.comp (primrec_int_mul.comp ha hu) (primrec_int_mul.comp hb hv)
  have hz := primrec_int_add.comp (primrec_int_mul.comp ha hv) (primrec_int_mul.comp hb hw)
  exact Primrec.ite hn
    (Primrec.and.comp (Primrec.ite (Primrec.eq.comp hu (.const 0)) (.const true) (.const false))
      (Primrec.ite (Primrec.eq.comp hv (.const 0)) (.const true) (.const false)))
    (Primrec.and.comp (lane_primrec late ht hD hu hw) (lane_primrec late ht hD hv hz))

theorem algorithm_primrec (late : Bool) : Primrec (algorithm late) := by
  have hc : Primrec fun p : List ℤ × List ℤ ↦ p.1.getD 0 0 :=
    (list_getD 0).comp fst (.const 0)
  have hu : Primrec fun p : List ℤ × List ℤ ↦ p.2.getD 0 0 :=
    (list_getD 0).comp snd (.const 0)
  exact Primrec.ite (Primrec.eq.comp (list_length.comp fst) (.const 0)) (.const true)
    (Primrec.ite (Primrec.eq.comp (list_length.comp fst) (.const 1))
      (test_primrec late (primrec_int_mul.comp hc hc) (.const 0) hu (primrec_int_mul.comp hc hu))
      (test_primrec late hc ((list_getD 0).comp fst (.const 1)) hu
        ((list_getD 0).comp snd (.const 1))))

end ArithmeticJets.OrderTwo
