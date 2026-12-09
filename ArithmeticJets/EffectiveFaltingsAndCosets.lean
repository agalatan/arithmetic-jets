module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section


namespace EffectiveFaltingsCosets

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
      value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section
namespace Arithmetic.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r
    + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

end Arithmetic.AmpleCotangent

end

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

end Corollaries.GeneratedCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) :
    Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b
    : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure LogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) →
      Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) →
      Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent ρ x y → Interior Λ x
      →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x
        y

namespace LogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

def InChart (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L)
    (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def Spanning : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

def Closed : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x (⁅D, D'⁆ : Derivation k L L)

def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z
      j)),
    Real.log (Ideal.absNorm v.asIdeal)

def Point (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

def Point.Has {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.Point L) (x : Fin (r + 1) →
    L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def Point.On {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P :
    ω.Point L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure GroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law
        j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y z o o' o'', P.Has x → Q.Has
      y →
    ((group L).sub P Q).Has z → ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
      ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D

def GroupLaw.Point {ω : LogForms ρ} (_ : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : Type :=
    ω.Point L

instance {ω : LogForms ρ} (G : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : AddCommGroup
    (G.Point L) :=
  G.group L

end LogForms

def Sized (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧ GeneratedCotangent.specialise θ q = p

def DataOfSize (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : LogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic.VojtaInequality.EffectiveForm.Bounded g μ ∧ aeval
      (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized g θ (ρ i)) ∧ ∀ a b l, Sized g θ
      (ω.c a b l)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace LogForms
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω :
    LogForms ρ)
  {K : Type} [Field K] [Algebra k K]

def IsGenericPoint (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω :
    LogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra
      k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

namespace LogForms

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.Point K) (p : ω.Point
    L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval
      p.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.SizedSubgroup {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) {E : Type}
        [Field E] [Algebra k E]
    (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ :
      G.Point L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.Has b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l,
        Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p

def LogForms.GroupLaw.LawsOfSize {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin
    (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw),
        ω.Spanning →
    ω.Closed → DataOfSize g θ ρ ω → G.LawsOfSize g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint o
        ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField
          F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup (A g) H ∧ Q.Has (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw),
        ω.Spanning →
    ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).On σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount z + ∑ i, coeffHeight (ρ i) + ∑ i, coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F :
              ℝ)|)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
    Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r +
    1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X →
      c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x
          y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X :
      Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law
          →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) →
        Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P *
          b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set
      A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X
            law

end AbelianSetting

namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

end Arithmetic.ConstantTuple

namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.BoundConstants.ConstantFamily

namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) *
    ConstantTuple.constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

end Arithmetic.BoundConstants

namespace Arithmetic.BoundConstants

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal
    auxiliaryConstant

end Arithmetic.BoundConstants

namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k +
    primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.VojtaInequality.EffectiveForm

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaEffective

open Arithmetic Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def vojtaConst : ℕ → ℕ := vojtaBound BoundConstants.constantZero blockSize

end Arithmetic.VojtaEffective

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
    Corollaries.LogCotangent

def AbelianVariety.Charts.IsCutOut {F : Ground} {A : AbelianVariety F} {r : ℕ} (c : A.Charts (r +
    1)) (e : ℕ)
    (S : Set (A.Point (algebraMap F Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic), Homogeneous τ ∧ (∀ i, (τ
      i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.Coordinates b y)

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X :
      Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law
          →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) →
        Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ c.IsCutOut (e g) H ∧
        c.IsCutOut (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting

def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V) fun g d =>
      Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V) fun
      g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) fun g
      d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)

def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)

def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)

def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight


end EffectiveFaltingsCosets



namespace EffectiveFaltings

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
      value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial
    Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r +
    1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X →
      c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x
          y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X :
      Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law
          →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) →
        Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P *
          b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set
      A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X
            law

end AbelianSetting

def StatementWith (a : ℕ → ℕ) : Prop :=
  Computable a ∧ (AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ∧ ∀ b, a b ≤ ack 17 (b + 5)

def Statement : Prop :=
  (∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist


end EffectiveFaltings

/-!
# Unconditional Computability, Ackermann Jump Bounds, and Effective Faltings Reductions

This section establishes without `sorry` or extra axioms:
1. Primitive recursiveness and `Computable` closure of `vojtaConst` and all iterates
   `jump^[j] vojtaConst` (the first conjunct of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`).
2. The uniform Ackermann upper bound `∀ j b, (jump^[j] vojtaConst) b ≤ ack (12 + j) (b + 5)`
   (the second conjunct of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`), via the 4-fold
   iteration invariant `∀ x, G x ≤ ((ack m)^[4]) x` for `m ≥ 4`.
3. Monotonicity of `OffCosetsWith` and `CosetListWith`, eliminating `AckermannBounds` from
   `EffectiveFaltingsCosets.Statement` and deducing `EffectiveFaltings.Statement` from
   `EffectiveFaltingsCosets.ExplicitWith`, `EffectiveFaltingsCosets.Statement`, or
   `AckermannBounds.1 ∧ AdditionLawsExist`.
-/

namespace EffectiveFaltingsCosets

section ComputabilityAndAckermann

open Arithmetic Arithmetic.ConstantTuple Arithmetic.BoundConstants
  Arithmetic.BoundConstants.ConstantFamily Arithmetic.VojtaInequality.EffectiveForm
  Arithmetic.VojtaEffective

lemma iterate_mul_eq_pow (a b : ℕ) : ((fun z : ℕ => z * a)^[b]) 1 = a ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ]

lemma primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec fun p : ℕ × ℕ => ((fun z : ℕ => z * p.1)^[p.2]) 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact h.of_eq fun ⟨a, b⟩ => iterate_mul_eq_pow a b

lemma primrec_pow_const (f : ℕ → ℕ) (hf : Primrec f) (c : ℕ) :
    Primrec fun k => f k ^ c :=
  primrec₂_nat_pow.comp hf (Primrec.const c)

lemma primrec_const_pow (c : ℕ) (f : ℕ → ℕ) (hf : Primrec f) :
    Primrec fun k => c ^ f k :=
  primrec₂_nat_pow.comp (Primrec.const c) hf

lemma nat_rec_sum_range (g : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + g j) n =
      ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [Finset.sum_range_succ, ih]

lemma primrec_sum_range_succ {g : ℕ → ℕ} (hg : Primrec g) :
    Primrec fun k => ∑ j ∈ Finset.range (k + 1), g j := by
  have hsum : Primrec fun n : ℕ => ∑ j ∈ Finset.range n, g j := by
    have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + g j)) :=
      Primrec.nat_rec₁ 0 (Primrec.nat_add.comp Primrec.snd (hg.comp Primrec.fst))
    exact hrec.of_eq (nat_rec_sum_range g)
  exact hsum.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

lemma primrec_jump {G : ℕ → ℕ} (hG : Primrec G) : Primrec (jump G) := by
  have h99 : Primrec fun b : ℕ => (G^[99]) b :=
    Primrec.nat_iterate (Primrec.const 99) Primrec.id (hG.comp Primrec.snd)
  exact Primrec.nat_iterate h99 Primrec.id (hG.comp Primrec.snd)

lemma primrec_constantSizeC : Primrec constantSizeC := by
  unfold constantSizeC
  exact primrec_const_pow 2 ( _ ) <|
    primrec_const_pow 2 ( _ ) <|
      primrec_const_pow 2 ( _ ) <|
        Primrec.nat_add.comp Primrec.id (Primrec.const 4)

lemma primrec_comparisonConstantDiagonal : Primrec comparisonConstantDiagonal := by
  have hb : Primrec fun k : ℕ => k ^ 2 := primrec_pow_const id Primrec.id 2
  have hE : Primrec fun k : ℕ =>
      100 * (k ^ 2 + 1) * k *
        (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1) := by
    have h1 : Primrec fun k : ℕ => 100 * (k ^ 2 + 1) * k :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 100)
          (Primrec.nat_add.comp hb (Primrec.const 1)))
        Primrec.id
    have h2b : Primrec fun k : ℕ => (2 * k ^ 2) ^ (k ^ 2) :=
      primrec₂_nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hb) hb
    have h2 : Primrec fun k : ℕ =>
        10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1 :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.const (10 ^ 4))
              (primrec_pow_const _ hb 2))
            h2b)
          Primrec.id)
        (Primrec.const 1)
    exact Primrec.nat_mul.comp h1 h2
  have hAb : Primrec fun k : ℕ =>
      4 * k * (5 + (k ^ 2 + 2) *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
        2 * k ^ 2) := by
    have hinner : Primrec fun k : ℕ =>
        5 + (k ^ 2 + 2) *
          (100 * (k ^ 2 + 1) * k *
            (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
          2 * k ^ 2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 5)
          (Primrec.nat_mul.comp (Primrec.nat_add.comp hb (Primrec.const 2)) hE))
        (Primrec.nat_mul.comp (Primrec.const 2) hb)
    exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) hinner
  have hH : Primrec fun k : ℕ =>
      (3 ^ (25 + k ^ 2) *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
          (k ^ 2 + 2)) ^ (8 * k ^ 2) := by
    have h3 : Primrec fun k : ℕ => 3 ^ (25 + k ^ 2) :=
      primrec_const_pow 3 _ (Primrec.nat_add.comp (Primrec.const 25) hb)
    have hEp : Primrec fun k : ℕ =>
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^ (k ^ 2 + 2) :=
      primrec₂_nat_pow.comp hE (Primrec.nat_add.comp hb (Primrec.const 2))
    exact primrec₂_nat_pow.comp (Primrec.nat_mul.comp h3 hEp)
      (Primrec.nat_mul.comp (Primrec.const 8) hb)
  have hY : Primrec fun k : ℕ =>
      7 * k *
        ((3 ^ (25 + k ^ 2) *
          (100 * (k ^ 2 + 1) * k *
            (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
            (k ^ 2 + 2)) ^ (8 * k ^ 2)) *
        k ^ 2 *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^ 3 *
        (4 * k * (5 + (k ^ 2 + 2) *
          (100 * (k ^ 2 + 1) * k *
            (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
          2 * k ^ 2)) ^ 2 :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.const 7) Primrec.id) hH) hb)
        (primrec_pow_const _ hE 3))
      (primrec_pow_const _ hAb 2)
  have htot :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp
              (Primrec.nat_mul.comp (Primrec.const 100) hb) Primrec.id)
            (primrec_pow_const _ hE 3))
          hAb)
        (primrec₂_nat_pow.comp hY (Primrec.nat_mul.comp (Primrec.const 2) hb)))
      (Primrec.const 100)
  exact htot.of_eq fun _ => rfl

lemma primrec_auxiliaryConstant : Primrec auxiliaryConstant := by
  unfold auxiliaryConstant
  exact primrec_const_pow 2 _ <|
    primrec_const_pow 2 _ <|
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 100000) Primrec.id)
        (Primrec.const 100000)

lemma primrec_constantZero : Primrec constantZero := by
  have hM : Primrec (constantM comparisonConstantDiagonal auxiliaryConstant) := by
    unfold constantM
    exact primrec_auxiliaryConstant.comp <|
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (primrec_comparisonConstantDiagonal.comp
          (Primrec.nat_mul.comp (Primrec.const 20) (primrec_pow_const id Primrec.id 4)))
  have hC : Primrec (constantC (constantM comparisonConstantDiagonal auxiliaryConstant)) := by
    unfold constantC
    exact Primrec.nat_mul.comp
      (Primrec.nat_add.comp (hM.comp primrec_constantSizeC) (Primrec.const 1))
      primrec_constantSizeC
  unfold constantZero derivativeConstant constantH
  exact primrec_pow_const _
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const (10 ^ 4)) (primrec_pow_const id Primrec.id 8))
      (Primrec.nat_add.comp
        (hC.comp (Primrec.nat_mul.comp (Primrec.const 1000) (primrec_pow_const id Primrec.id 8)))
        (Primrec.const 1)))
    2

lemma primrec_blockSize : Primrec blockSize := by
  have hpe : Primrec primitiveElementConstant := by
    unfold primitiveElementConstant
    exact Primrec.nat_mul.comp (Primrec.const 16)
      (primrec_pow_const _ (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) 3)
  have hnf : Primrec normFormConstant := by
    unfold normFormConstant
    exact Primrec.nat_mul.comp (Primrec.const 16)
      (primrec_pow_const _ (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 5)
  have hcr : Primrec fun k : ℕ => cRel k k := by
    unfold cRel
    exact Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 128)
        (primrec_pow_const _ (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 2))
      (primrec_pow_const _ (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) 5)
  unfold blockSize
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 32)
      (primrec_pow_const _ (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) 2))
    (Primrec.nat_add.comp (Primrec.nat_add.comp hcr hnf) hpe)

lemma primrec_baseBound_zero : Primrec (baseBound constantZero blockSize) := by
  unfold baseBound
  have h1 : Primrec fun k : ℕ => (k + 2) ^ (k + 2) :=
    primrec₂_nat_pow.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
  have hterm : Primrec fun j : ℕ => (constantZero (blockSize j) + 1) * (blockSize j + 1) :=
    Primrec.nat_mul.comp
      (Primrec.nat_add.comp (primrec_constantZero.comp primrec_blockSize) (Primrec.const 1))
      (Primrec.nat_add.comp primrec_blockSize (Primrec.const 1))
  exact Primrec.nat_add.comp h1 (primrec_sum_range_succ hterm)

lemma primrec_jump_iter {G : ℕ → ℕ} (hG : Primrec G) :
    ∀ j : ℕ, Primrec (jump^[j] G)
  | 0 => hG
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact primrec_jump (primrec_jump_iter hG j)

theorem primrec_vojtaConst : Primrec vojtaConst :=
  primrec_jump_iter primrec_baseBound_zero 7

theorem primrec_jump_iter_vojtaConst (j : ℕ) : Primrec (jump^[j] vojtaConst) :=
  primrec_jump_iter primrec_vojtaConst j

/-- Unconditional proof of the first conjunct of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`:
every `jump`-iterate of `vojtaConst` is computable. -/
theorem computable_jump_iter_vojtaConst (j : ℕ) : Computable (jump^[j] vojtaConst) :=
  (primrec_jump_iter_vojtaConst j).to_comp

/-! ### Ackermann 3-level domination calculus and 4-fold `jump` invariant -/

lemma two_pow_le_ack_three (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three]
  have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have h2 : 2 ^ (x + 3) = 2 ^ x * 8 := by rw [Nat.pow_add]
  omega

lemma le_ack_three_self (x : ℕ) : x ≤ ack 3 x :=
  (lt_ack_right 3 x).le

lemma ack_iter_mono (m r : ℕ) : Monotone ((ack m)^[r]) := by
  induction r with
  | zero => exact monotone_id
  | succ r ih =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ack_mono_right m (ih hab)

lemma self_le_ack_iter (m r x : ℕ) : x ≤ ((ack m)^[r]) x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_ack_right m _).le

lemma mul_le_ack_three (x y : ℕ) : x * y ≤ ack 3 (x + y) := by
  calc
    x * y ≤ 2 ^ x * 2 ^ y :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (x + y) := (Nat.pow_add 2 x y).symm
    _ ≤ ack 3 (x + y) := two_pow_le_ack_three (x + y)

lemma pow_le_ack_three_two (x y : ℕ) : x ^ y ≤ ack 3 (ack 3 (x + y)) := by
  calc
    x ^ y ≤ (2 ^ x) ^ y := Nat.pow_le_pow_left Nat.lt_two_pow_self.le y
    _ = 2 ^ (x * y) := (Nat.pow_mul 2 x y).symm
    _ ≤ ack 3 (x * y) := two_pow_le_ack_three (x * y)
    _ ≤ ack 3 (ack 3 (x + y)) := ack_mono_right 3 (mul_le_ack_three x y)

lemma two_mul_add_three_le_two_pow (u : ℕ) : 2 * u + 3 ≤ 2 ^ (u + 3) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have h1 : 1 ≤ 2 ^ (u + 3) := Nat.one_le_two_pow
    have h2 : 2 ^ (u + 1 + 3) = 2 * 2 ^ (u + 3) := by
      rw [Nat.add_right_comm u 1 3, Nat.pow_succ']
    omega

lemma add_self_le_ack_three (u : ℕ) : u + u ≤ ack 3 u := by
  rw [ack_three]
  have h := two_mul_add_three_le_two_pow u
  omega

/-- Auxiliary domination predicate: `f k ≤ ((ack 3)^[r]) (k + C)` for all `k`. -/
def DomBy (r C : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, f k ≤ ((ack 3)^[r]) (k + C)

lemma DomBy.mono {r r' C C' : ℕ} {f : ℕ → ℕ} (hr : r ≤ r') (hC : C ≤ C') (hf : DomBy r C f) :
    DomBy r' C' f := by
  intro k
  calc
    f k ≤ ((ack 3)^[r]) (k + C) := hf k
    _ ≤ ((ack 3)^[r]) (k + C') := ack_iter_mono 3 r (Nat.add_le_add_left hC k)
    _ ≤ ((ack 3)^[r' - r]) (((ack 3)^[r]) (k + C')) := self_le_ack_iter 3 (r' - r) _
    _ = ((ack 3)^[r' - r + r]) (k + C') := (Function.iterate_add_apply (ack 3) (r' - r) r _).symm
    _ = ((ack 3)^[r']) (k + C') := by rw [Nat.sub_add_cancel hr]

lemma DomBy.const (c : ℕ) : DomBy 0 c (fun _ => c) := fun k => Nat.le_add_left c k

lemma DomBy.id : DomBy 0 0 (fun k => k) := fun k => by simp

lemma DomBy.add {r₁ C₁ r₂ C₂ : ℕ} {f g : ℕ → ℕ}
    (hf : DomBy r₁ C₁ f) (hg : DomBy r₂ C₂ g) :
    DomBy (max r₁ r₂ + 1) (max C₁ C₂) (fun k => f k + g k) := by
  have hf' := hf.mono (le_max_left r₁ r₂) (le_max_left C₁ C₂)
  have hg' := hg.mono (le_max_right r₁ r₂) (le_max_right C₁ C₂)
  intro k
  set U := ((ack 3)^[max r₁ r₂]) (k + max C₁ C₂)
  calc
    f k + g k ≤ U + U := Nat.add_le_add (hf' k) (hg' k)
    _ ≤ ack 3 U := add_self_le_ack_three U
    _ = ((ack 3)^[max r₁ r₂ + 1]) (k + max C₁ C₂) :=
      (Function.iterate_succ_apply' (ack 3) (max r₁ r₂) _).symm

lemma DomBy.mul {r₁ C₁ r₂ C₂ : ℕ} {f g : ℕ → ℕ}
    (hf : DomBy r₁ C₁ f) (hg : DomBy r₂ C₂ g) :
    DomBy (max r₁ r₂ + 2) (max C₁ C₂) (fun k => f k * g k) := by
  have hf' := hf.mono (le_max_left r₁ r₂) (le_max_left C₁ C₂)
  have hg' := hg.mono (le_max_right r₁ r₂) (le_max_right C₁ C₂)
  intro k
  set U := ((ack 3)^[max r₁ r₂]) (k + max C₁ C₂)
  calc
    f k * g k ≤ U * U := Nat.mul_le_mul (hf' k) (hg' k)
    _ ≤ ack 3 (U + U) := mul_le_ack_three U U
    _ ≤ ack 3 (ack 3 U) := ack_mono_right 3 (add_self_le_ack_three U)
    _ = ((ack 3)^[max r₁ r₂ + 2]) (k + max C₁ C₂) := by
      show ack 3 (ack 3 U) = ((ack 3)^[(max r₁ r₂ + 1) + 1]) (k + max C₁ C₂)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']

lemma DomBy.pow {r₁ C₁ r₂ C₂ : ℕ} {f g : ℕ → ℕ}
    (hf : DomBy r₁ C₁ f) (hg : DomBy r₂ C₂ g) :
    DomBy (max r₁ r₂ + 3) (max C₁ C₂) (fun k => f k ^ g k) := by
  have hsum := hf.add hg
  intro k
  calc
    f k ^ g k ≤ ack 3 (ack 3 (f k + g k)) := pow_le_ack_three_two (f k) (g k)
    _ ≤ ack 3 (ack 3 (((ack 3)^[max r₁ r₂ + 1]) (k + max C₁ C₂))) :=
      ack_mono_right 3 (ack_mono_right 3 (hsum k))
    _ = ((ack 3)^[max r₁ r₂ + 3]) (k + max C₁ C₂) := by
      show _ = ((ack 3)^[((max r₁ r₂ + 1) + 1) + 1]) (k + max C₁ C₂)
      simp only [Function.iterate_succ_apply']

lemma DomBy.comp {r₁ C₁ r₂ C₂ : ℕ} {f g : ℕ → ℕ}
    (hf : DomBy r₁ C₁ f) (hg : DomBy r₂ C₂ g) :
    DomBy (r₁ + (r₂ + 1)) (max C₁ C₂) (fun k => f (g k)) := by
  intro k
  set C := max C₁ C₂
  have hg' : g k ≤ ((ack 3)^[r₂]) (k + C) :=
    (hg.mono le_rfl (le_max_right C₁ C₂)) k
  have hC1 : C₁ ≤ ((ack 3)^[r₂]) (k + C) := by
    calc
      C₁ ≤ C := le_max_left C₁ C₂
      _ ≤ k + C := Nat.le_add_left C k
      _ ≤ ((ack 3)^[r₂]) (k + C) := self_le_ack_iter 3 r₂ (k + C)
  calc
    f (g k) ≤ ((ack 3)^[r₁]) (g k + C₁) := hf (g k)
    _ ≤ ((ack 3)^[r₁]) (((ack 3)^[r₂]) (k + C) + ((ack 3)^[r₂]) (k + C)) :=
      ack_iter_mono 3 r₁ (Nat.add_le_add hg' hC1)
    _ ≤ ((ack 3)^[r₁]) (ack 3 (((ack 3)^[r₂]) (k + C))) :=
      ack_iter_mono 3 r₁ (add_self_le_ack_three _)
    _ = ((ack 3)^[r₁]) (((ack 3)^[r₂ + 1]) (k + C)) := by
      rw [Function.iterate_succ_apply']
    _ = ((ack 3)^[r₁ + (r₂ + 1)]) (k + C) :=
      (Function.iterate_add_apply (ack 3) r₁ (r₂ + 1) (k + C)).symm

lemma DomBy.sum_range {r C : ℕ} {h : ℕ → ℕ} (hh : DomBy r C h) :
    DomBy (r + 3) (max 1 C) (fun k => ∑ j ∈ Finset.range (k + 1), h j) := by
  have hpoint : ∀ k, ∑ j ∈ Finset.range (k + 1), h j ≤ (k + 1) * ((ack 3)^[r]) (k + C) := by
    intro k
    have hle : ∀ j ∈ Finset.range (k + 1), h j ≤ ((ack 3)^[r]) (k + C) := by
      intro j hj
      rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      exact (hh j).trans (ack_iter_mono 3 r (Nat.add_le_add_right hj C))
    calc
      ∑ j ∈ Finset.range (k + 1), h j ≤
          ∑ _j ∈ Finset.range (k + 1), ((ack 3)^[r]) (k + C) := Finset.sum_le_sum hle
      _ = (k + 1) * ((ack 3)^[r]) (k + C) := by simp [Finset.sum_const, smul_eq_mul]
  have hk1 : DomBy 1 1 (fun k => k + 1) := DomBy.id.add (DomBy.const 1)
  have hbound : DomBy r C (fun k => ((ack 3)^[r]) (k + C)) := fun _ => le_rfl
  have hmul := hk1.mul hbound
  intro k
  exact (hpoint k).trans ((hmul.mono (by omega) le_rfl) k)

lemma domBy_baseBound_zero :
    ∃ R C₀ : ℕ, R + C₀ ≤ 300000 ∧ DomBy R C₀ (baseBound constantZero blockSize) := by
  have h_csc : DomBy 10 4 constantSizeC := by
    unfold constantSizeC
    exact ((DomBy.const 2).pow
      ((DomBy.const 2).pow ((DomBy.const 2).pow (DomBy.id.add (DomBy.const 4))))).mono
      (by omega) (by omega)
  have h_b : DomBy 3 2 (fun k => k ^ 2) := DomBy.id.pow (DomBy.const 2)
  have h_E : DomBy 19 10000
      (fun k => 100 * (k ^ 2 + 1) * k *
        (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) := by
    have h1 := ((DomBy.const 100).mul (h_b.add (DomBy.const 1))).mul DomBy.id
    have h2b := ((DomBy.const 2).mul h_b).pow h_b
    have h2 := ((((DomBy.const 10000).mul (h_b.pow (DomBy.const 2))).mul h2b).mul DomBy.id).add
      (DomBy.const 1)
    exact (h1.mul h2).mono (by omega) (by omega)
  have h_Ab : DomBy 27 10000
      (fun k => 4 * k * (5 + (k ^ 2 + 2) *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
        2 * k ^ 2)) := by
    have hin := ((DomBy.const 5).add ((h_b.add (DomBy.const 2)).mul h_E)).add
      ((DomBy.const 2).mul h_b)
    exact (((DomBy.const 4).mul DomBy.id).mul hin).mono (by omega) (by omega)
  have h_H : DomBy 28 10000
      (fun k => (3 ^ (25 + k ^ 2) *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
          (k ^ 2 + 2)) ^ (8 * k ^ 2)) := by
    have h3 := (DomBy.const 3).pow ((DomBy.const 25).add h_b)
    have hEp := h_E.pow (h_b.add (DomBy.const 2))
    exact ((h3.mul hEp).pow ((DomBy.const 8).mul h_b)).mono (by omega) (by omega)
  have h_Y : DomBy 39 10000
      (fun k => 7 * k *
        ((3 ^ (25 + k ^ 2) *
          (100 * (k ^ 2 + 1) * k *
            (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^
            (k ^ 2 + 2)) ^ (8 * k ^ 2)) *
        k ^ 2 *
        (100 * (k ^ 2 + 1) * k *
          (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) ^ 3 *
        (4 * k * (5 + (k ^ 2 + 2) *
          (100 * (k ^ 2 + 1) * k *
            (10 ^ 4 * (k ^ 2) ^ 2 * (2 * k ^ 2) ^ (k ^ 2) * k + 1)) +
          2 * k ^ 2)) ^ 2) := by
    have p1 := (((((DomBy.const 7).mul DomBy.id).mul h_H).mul h_b).mul
      (h_E.pow (DomBy.const 3))).mul (h_Ab.pow (DomBy.const 2))
    exact p1.mono (by omega) (by omega)
  have h_ccd : DomBy 53 10000 comparisonConstantDiagonal := by
    have p := ((((((DomBy.const 100).mul h_b).mul DomBy.id).mul
      (h_E.pow (DomBy.const 3))).mul h_Ab).mul
        (h_Y.pow ((DomBy.const 2).mul h_b))).add (DomBy.const 100)
    intro k
    exact (p.mono (by omega) (by omega)) k
  have h_aux : DomBy 9 100000 auxiliaryConstant := by
    unfold auxiliaryConstant
    exact ((DomBy.const 2).pow ((DomBy.const 2).pow
      (((DomBy.const 100000).mul DomBy.id).add (DomBy.const 100000)))).mono (by omega) (by omega)
  have h_cM : DomBy 74 100000 (constantM comparisonConstantDiagonal auxiliaryConstant) := by
    have h20 := (DomBy.const 20).mul (DomBy.id.pow (DomBy.const 4))
    have harg := ((DomBy.const 2).mul DomBy.id).mul (h_ccd.comp h20)
    exact (h_aux.comp harg).mono (by omega) (by omega)
  have h_cC : DomBy 88 100000
      (constantC (constantM comparisonConstantDiagonal auxiliaryConstant)) := by
    have h1 := ((h_cM.comp h_csc).add (DomBy.const 1)).mul h_csc
    exact h1.mono (by omega) (by omega)
  have h_c0 : DomBy 103 100000 constantZero := by
    have hk8 := DomBy.id.pow (DomBy.const 8)
    have h1000 := (DomBy.const 1000).mul hk8
    have hin := (((DomBy.const 10000).mul hk8).mul
      ((h_cC.comp h1000).add (DomBy.const 1))).pow (DomBy.const 2)
    exact hin.mono (by omega) (by omega)
  have h_bs : DomBy 15 128 blockSize := by
    have hpe : DomBy 6 16 primitiveElementConstant :=
      ((DomBy.const 16).mul ((DomBy.id.add (DomBy.const 1)).pow (DomBy.const 3))).mono
        (by omega) (by omega)
    have hnf : DomBy 6 16 normFormConstant :=
      ((DomBy.const 16).mul ((DomBy.id.add (DomBy.const 2)).pow (DomBy.const 5))).mono
        (by omega) (by omega)
    have hcr : DomBy 10 128 (fun k => cRel k k) :=
      (((DomBy.const 128).mul ((DomBy.id.add (DomBy.const 2)).pow (DomBy.const 2))).mul
        ((DomBy.id.add (DomBy.const 2)).pow (DomBy.const 5))).mono (by omega) (by omega)
    exact (((DomBy.const 32).mul ((DomBy.id.add (DomBy.const 1)).pow (DomBy.const 2))).mul
      ((hcr.add hnf).add hpe)).mono (by omega) (by omega)
  have h_term : DomBy 122 100000
      (fun j => (constantZero (blockSize j) + 1) * (blockSize j + 1)) :=
    (((h_c0.comp h_bs).add (DomBy.const 1)).mul (h_bs.add (DomBy.const 1))).mono
      (by omega) (by omega)
  have h_base : DomBy 126 100000 (baseBound constantZero blockSize) := by
    have hlead := (DomBy.id.add (DomBy.const 2)).pow (DomBy.id.add (DomBy.const 2))
    exact (hlead.add h_term.sum_range).mono (by omega) (by omega)
  exact ⟨126, 100000, by omega, h_base⟩

lemma ack_iterate_le (m s t x : ℕ) (hx : x ≤ ack (m + 1) s) :
    ((ack m)^[t]) x ≤ ack (m + 1) (s + t) := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc s t 1, ack_succ_succ m (s + t)]
    exact ack_mono_right m ih

lemma ack_iterate_le_self_add (m t x : ℕ) :
    ((ack m)^[t]) x ≤ ack (m + 1) (x + t) :=
  ack_iterate_le m x t x (lt_ack_right (m + 1) x).le

lemma strictMono_add_le {f : ℕ → ℕ} (hf : StrictMono f) (a b : ℕ) :
    f a + b ≤ f (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc a b 1]
    have hlt : f (a + b) < f (a + b + 1) := hf (Nat.lt_succ_self (a + b))
    omega

lemma ack_four_zero : ack 4 0 = 13 := by
  rw [ack_succ_zero, ack_three]
  norm_num

lemma ack_four_one : ack 4 1 = 65533 := by
  rw [ack_succ_succ, ack_four_zero, ack_three]
  norm_num

lemma ack_five_zero : ack 5 0 = 65533 := by
  rw [ack_succ_zero, ack_four_one]

lemma ack_four_two_ge : 1048576 ≤ ack 4 2 := by
  rw [ack_succ_succ, ack_four_one]
  have h20 : 1048576 = 2 ^ 20 := by norm_num
  have hle : (20 : ℕ) ≤ 65533 := Nat.le_add_right 20 65513
  exact (le_of_eq h20).trans ((two_pow_le_ack_three 20).trans (ack_mono_right 3 hle))

lemma baseBound_le_ack_four_iter4 (k : ℕ) :
    baseBound constantZero blockSize k ≤ ((ack 4)^[4]) k := by
  obtain ⟨R, C₀, hRC, hdom⟩ := domBy_baseBound_zero
  have h1 : baseBound constantZero blockSize k ≤ ack 4 (k + C₀ + R) :=
    (hdom k).trans (ack_iterate_le_self_add 3 R (k + C₀))
  have h2 : k + C₀ + R ≤ ((ack 4)^[2]) k := by
    have h42 := ack_four_two_ge
    have h4k : 2 + k ≤ ack 4 k := by
      have h0 : 13 + k ≤ ack 4 (0 + k) := by
        rw [← ack_four_zero]
        exact strictMono_add_le (ack_strictMono_right 4) 0 k
      simp only [Nat.zero_add] at h0
      omega
    have h44k : ack 4 2 + k ≤ ack 4 (ack 4 k) :=
      (strictMono_add_le (ack_strictMono_right 4) 2 k).trans (ack_mono_right 4 h4k)
    calc
      k + C₀ + R ≤ 1048576 + k := by omega
      _ ≤ ack 4 2 + k := Nat.add_le_add_right h42 k
      _ ≤ ack 4 (ack 4 k) := h44k
      _ = ((ack 4)^[2]) k := rfl
  calc
    baseBound constantZero blockSize k ≤ ack 4 (k + C₀ + R) := h1
    _ ≤ ack 4 (((ack 4)^[2]) k) := ack_mono_right 4 h2
    _ = ((ack 4)^[3]) k := (Function.iterate_succ_apply' (ack 4) 2 k).symm
    _ ≤ ((ack 4)^[4]) k := by
      rw [show (4 : ℕ) = 1 + 3 by rfl, Function.iterate_add_apply]
      exact self_le_ack_iter 4 1 _

lemma monotone_iterate {H : ℕ → ℕ} (hH : Monotone H) (c : ℕ) : Monotone (H^[c]) := by
  induction c with
  | zero => exact monotone_id
  | succ c ihc =>
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hH (ihc hab)

lemma iterate_le_of_le_iterate {G H : ℕ → ℕ} {c : ℕ} (hH : Monotone H)
    (hGH : ∀ x, G x ≤ (H^[c]) x) (t x : ℕ) :
    (G^[t]) x ≤ (H^[c * t]) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ, Nat.add_comm _ c,
      Function.iterate_add_apply]
    exact (hGH ((G^[t]) x)).trans (monotone_iterate hH c ih)

lemma five_mul_add_three_le_two_pow : ∀ u : ℕ, 2 ≤ u → 5 * u + 3 ≤ 2 ^ (u + 3)
  | 0, _ => by omega
  | 1, _ => by omega
  | 2, _ => by norm_num
  | u + 3, _ => by
    have ih := five_mul_add_three_le_two_pow (u + 2) (by omega)
    have hpow : 2 ^ (u + 3 + 3) = 2 * 2 ^ (u + 2 + 3) := by
      have : u + 3 + 3 = (u + 2 + 3) + 1 := by omega
      rw [this, Nat.pow_succ']
    omega

lemma five_mul_le_ack_three (u : ℕ) (hu : 2 ≤ u) : 5 * u ≤ ack 3 u := by
  rw [ack_three]
  have h := five_mul_add_three_le_two_pow u hu
  omega

/-- Key 4-fold Ackermann `jump` invariant: for `m ≥ 4`, if `G` is bounded by `((ack m)^[4])`,
then `jump G` is bounded by `((ack (m + 1))^[4])`. -/
lemma jump_le_ack_succ_iter4 {m : ℕ} (hm : 4 ≤ m) {G : ℕ → ℕ}
    (hG : ∀ x, G x ≤ ((ack m)^[4]) x) (b : ℕ) :
    jump G b ≤ ((ack (m + 1))^[4]) b := by
  set M := m + 1
  have hM5 : 5 ≤ M := by omega
  have hM0 : 65533 ≤ ack M 0 := by
    rw [← ack_five_zero]
    exact ack_mono_left 0 hM5
  have hb396 : b + 396 ≤ ack M b := by
    have h0b : ack M 0 + b ≤ ack M (0 + b) :=
      strictMono_add_le (ack_strictMono_right M) 0 b
    simp only [Nat.zero_add] at h0b
    omega
  set U := ((ack M)^[2]) b
  have hN : (G^[99]) b ≤ U := by
    calc
      (G^[99]) b ≤ ((ack m)^[4 * 99]) b :=
        iterate_le_of_le_iterate (ack_mono_right m) hG 99 b
      _ ≤ ack M (b + 396) := ack_iterate_le_self_add m 396 b
      _ ≤ ack M (ack M b) := ack_mono_right M hb396
      _ = U := rfl
  have hbU : b ≤ U := self_le_ack_iter M 2 b
  have hU2 : 2 ≤ U := by
    have h0U : ack M 0 ≤ U := by
      calc
        ack M 0 ≤ ack M (ack M b) := ack_mono_right M (Nat.zero_le _)
        _ = U := rfl
    omega
  have h5U : b + 4 * (G^[99]) b ≤ ack M U := by
    calc
      b + 4 * (G^[99]) b ≤ U + 4 * U := Nat.add_le_add hbU (Nat.mul_le_mul_left 4 hN)
      _ = 5 * U := by omega
      _ ≤ ack 3 U := five_mul_le_ack_three U hU2
      _ ≤ ack M U := ack_mono_left U (by omega)
  calc
    jump G b = (G^[(G^[99]) b]) b := rfl
    _ ≤ ((ack m)^[4 * (G^[99]) b]) b :=
      iterate_le_of_le_iterate (ack_mono_right m) hG ((G^[99]) b) b
    _ ≤ ack M (b + 4 * (G^[99]) b) := ack_iterate_le_self_add m (4 * (G^[99]) b) b
    _ ≤ ack M (ack M U) := ack_mono_right M h5U
    _ = ((ack M)^[4]) b := rfl

lemma jump_iter_baseBound_le (t b : ℕ) :
    ((jump^[t]) (baseBound constantZero blockSize)) b ≤ ((ack (4 + t))^[4]) b := by
  induction t generalizing b with
  | zero => simpa using baseBound_le_ack_four_iter4 b
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ]
    exact jump_le_ack_succ_iter4 (by omega) ih b

/-- Unconditional proof of the second conjunct of `EffectiveFaltingsCosets.ExplicitWith vojtaConst`:
every `jump`-iterate of `vojtaConst` satisfies the `ack (12 + j) (b + 5)` bound. -/
theorem jump_iter_vojtaConst_le_ack (j b : ℕ) :
    (jump^[j] vojtaConst) b ≤ ack (12 + j) (b + 5) := by
  have h1 : (jump^[j] vojtaConst) b ≤ ((ack (11 + j))^[4]) b := by
    unfold vojtaConst vojtaBound
    rw [← Function.iterate_add_apply jump j 7]
    have h47 : 4 + (j + 7) = 11 + j := by omega
    rw [← h47]
    exact jump_iter_baseBound_le (j + 7) b
  have h2 : ack (12 + j) (b + 5) = ((ack (11 + j))^[4]) (ack (12 + j) (b + 1)) := by
    have h12 : 12 + j = (11 + j) + 1 := by omega
    have hb5 : b + 5 = (b + 1) + 1 + 1 + 1 + 1 := by omega
    rw [h12, hb5, ack_succ_succ, ack_succ_succ, ack_succ_succ, ack_succ_succ]
    rfl
  rw [h2]
  refine h1.trans (ack_iter_mono (11 + j) 4 ?_)
  exact (Nat.le_succ b).trans (lt_ack_right (12 + j) (b + 1)).le

end ComputabilityAndAckermann

section MonotonicityAndReductions

open NumberField IsDedekindDomain Height Module MvPolynomial
  Arithmetic.VojtaInequality.EffectiveForm Corollaries.LogCotangent AbelianSetting

lemma coeffHeight_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) :
    0 ≤ coeffHeight p := by
  unfold coeffHeight
  refine Finset.sum_nonneg fun α _ => ?_
  exact zero_le_logHeight₁ (p.coeff α)

lemma one_add_log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := by
  have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have h1z : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hne
  have h1r : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    exact_mod_cast h1z
  have hlog : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := Real.log_nonneg h1r
  linarith

lemma boundaryCount_nonneg {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.boundaryCount z := by
  unfold LogForms.boundaryCount
  refine finsum_nonneg fun v => finsum_nonneg fun _ => ?_
  have hmem : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 F)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot
  have hpos : 0 < Ideal.absNorm v.asIdeal :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr hmem
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hpos
  exact Real.log_nonneg h1

lemma Bounded.mono {g g' : ℕ} (hg : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

lemma Exceptional.mono {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  rcases ht with ⟨H, hne, hB, hev⟩
  exact ⟨H, hne, Bounded.mono he hB, hev⟩

lemma AlgOfSize.mono {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K]
    {y : τ → K} {x : K} (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  Exceptional.mono hg hx

lemma SizedSubgroup.mono {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw)
    {g g' : ℕ} (hg : g ≤ g') {E : Type} [Field E] [Algebra k E]
    {H : AddSubgroup (G.Point E)} (hH : G.SizedSubgroup g H) :
    G.SizedSubgroup g' H := by
  rcases hH with ⟨L, hFL, hAkL, hAEL, hST, δ, o, b, T, hHas, hbo, hInd, hAlg, hSpec⟩
  exact ⟨L, hFL, hAkL, hAEL, hST, δ, o, b, T, hHas, hbo, hInd,
    fun l => AlgOfSize.mono hg (hAlg l), hSpec⟩

theorem OffCosetsWith.mono {a a' : ℕ → ℕ} {B B' : ℕ → ℕ → ℕ}
    (ha : ∀ g, a g ≤ a' g) (hB : ∀ g d, B g d ≤ B' g d)
    (h : OffCosetsWith a B) : OffCosetsWith a' B' := by
  intro g F _ A r c X m n σ law hHom hX hLaw hmnr hdegσ hdeglaw P z hCoord hPX
  rcases h g F A r c X m n σ law hHom hX hLaw hmnr hdegσ hdeglaw P z hCoord hPX with
    hInf | hBound
  · exact Or.inl hInf
  · refine Or.inr (hBound.trans ?_)
    have hS : 0 ≤ ∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l) :=
      add_nonneg (Finset.sum_nonneg fun i _ => coeffHeight_nonneg _)
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => coeffHeight_nonneg _)
    have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := one_add_log_abs_discr_nonneg F
    have haR : (a g : ℝ) ≤ (a' g : ℝ) := by exact_mod_cast ha g
    have hBR : (B g (finrank ℚ F) : ℝ) ≤ (B' g (finrank ℚ F) : ℝ) := by
      exact_mod_cast hB g (finrank ℚ F)
    exact add_le_add (mul_le_mul_of_nonneg_right haR hS) (mul_le_mul_of_nonneg_right hBR hD)

theorem CosetListWith.mono {A A' : ℕ → ℕ} {B B' : ℕ → ℕ → ℕ}
    (hA : ∀ g, A g ≤ A' g) (hB : ∀ g d, B g d ≤ B' g d)
    (h : CosetListWith A B) : CosetListWith A' B' := by
  intro g k _ _ θ r ι ι' _ ρ hHomρ ω G hSpan hClosed hData hLaws
    K _ _ o ζ hGen σ hHomσ hSizedσ F E _ _ _ _ _ _ _ _ z P hHas hOn
  rcases h g k θ r ι ι' ρ hHomρ ω G hSpan hClosed hData hLaws K o ζ hGen σ hHomσ hSizedσ
    F E z P hHas hOn with ⟨H, Q, F', hNFF', y, hSub, hQ, hPQ, hHOn, hdegF', hHt⟩
  refine ⟨H, Q, F', hNFF', y, SizedSubgroup.mono G (hA g) hSub, hQ, hPQ, hHOn,
    hdegF'.trans (hA g), ?_⟩
  refine hHt.trans ?_
  have hBC : 0 ≤ ω.boundaryCount z := boundaryCount_nonneg ω z
  have hD : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := one_add_log_abs_discr_nonneg F
  have hAR : (A g : ℝ) ≤ (A' g : ℝ) := by exact_mod_cast hA g
  have hBR : (B g (finrank ℚ F) : ℝ) ≤ (B' g (finrank ℚ F) : ℝ) := by
    exact_mod_cast hB g (finrank ℚ F)
  exact add_le_add (mul_le_mul_of_nonneg_right hAR hBC) (mul_le_mul_of_nonneg_right hBR hD)

/-- `ExplicitWith V` unconditionally implies `AckermannBounds` for every `V : ℕ → ℕ`. -/
theorem explicitWith_imp_ackermannBounds (V : ℕ → ℕ) (h : ExplicitWith V) :
    AckermannBounds := by
  rcases h with ⟨_, hAck, _, hOff, _, hList⟩
  refine ⟨?_, ?_⟩
  · refine OffCosetsWith.mono (fun g => ?_) (fun g d => ?_) hOff
    · simpa using hAck 5 g
    · simpa [Nat.add_assoc] using hAck 5 (g + d)
  · refine CosetListWith.mono (fun g => ?_) (fun g d => ?_) hList
    · simpa using hAck 6 g
    · simpa [Nat.add_assoc] using hAck 6 (g + d)

/-- `OffCutCosetsWith` implies `OffCosetsWith` by forgetting the cut-out degree witnesses. -/
theorem offCosetsWith_of_offCutCosetsWith {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {e : ℕ → ℕ}
    (h : OffCutCosetsWith a B e) : OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hHom hX hLaw hmnr hdegσ hdeglaw P z hCoord hPX
  rcases h g F A r c X m n σ law hHom hX hLaw hmnr hdegσ hdeglaw P z hCoord hPX with
    ⟨H, hInf, _, _, hSub⟩ | hBound
  · exact Or.inl ⟨H, hInf, hSub⟩
  · exact Or.inr hBound

theorem cutOutInWeight_imp_ackermannOffCosets (h : CutOutInWeight) :
    AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5) :=
  offCosetsWith_of_offCutCosetsWith h

/-- Elimination of the redundant top-level `AckermannBounds` conjunct from
`EffectiveFaltingsCosets.Statement`. -/
theorem effectiveFaltingsCosets_statement_iff :
    Statement ↔ ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ CutOutInWeight := by
  constructor
  · rintro ⟨hExp, _, hCut⟩
    exact ⟨hExp, hCut⟩
  · rintro ⟨hExp, hCut⟩
    exact ⟨hExp, explicitWith_imp_ackermannBounds _ hExp, hCut⟩

/-- Four-obligation reduction of `ExplicitWith vojtaConst`, discharging its first two
computability and Ackermann-domination conjuncts unconditionally. -/
theorem explicitWith_vojtaConst_iff :
    ExplicitWith Arithmetic.VojtaEffective.vojtaConst ↔
      AdditionLawsExist ∧
      (OffCosetsWith (jump^[5] Arithmetic.VojtaEffective.vojtaConst) fun g d =>
        jump^[5] Arithmetic.VojtaEffective.vojtaConst (g + d)) ∧
      (CosetsUniform (jump^[4] Arithmetic.VojtaEffective.vojtaConst) fun g d =>
        jump^[4] Arithmetic.VojtaEffective.vojtaConst (g + d)) ∧
      CosetListWith (jump^[6] Arithmetic.VojtaEffective.vojtaConst) fun g d =>
        jump^[6] Arithmetic.VojtaEffective.vojtaConst (g + d) := by
  unfold ExplicitWith
  exact ⟨fun ⟨_, _, h3, h4, h5, h6⟩ => ⟨h3, h4, h5, h6⟩,
    fun ⟨h3, h4, h5, h6⟩ =>
      ⟨computable_jump_iter_vojtaConst, jump_iter_vojtaConst_le_ack, h3, h4, h5, h6⟩⟩

end MonotonicityAndReductions

end EffectiveFaltingsCosets

/-! ### Cross-Archive Bridge: `EffectiveFaltingsCosets` $\Longrightarrow$ `EffectiveFaltings` -/

namespace EffectiveFaltingsBridge

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial

/-- Structural translation of an abelian variety from `EffectiveFaltings.AbelianSetting`
to `EffectiveFaltingsCosets.AbelianSetting`. -/
def toCosetsVariety {K : Type} [Field K]
    (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K where
  toGrp := A.toGrp
  proper := A.proper
  integral := A.integral

/-- Structural translation of affine ratio charts from `EffectiveFaltings.AbelianSetting`
to `EffectiveFaltingsCosets.AbelianSetting`. -/
def toCosetsCharts {K : EffectiveFaltings.AbelianSetting.Ground} {m : ℕ}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety K}
    (c : A.Charts m) : (toCosetsVariety A).Charts m where
  domain := c.domain
  ratio := c.ratio
  affine := c.affine
  cover := c.cover
  ratio_self := c.ratio_self
  inf_eq := c.inf_eq
  ratio_mul := c.ratio_mul
  generate := c.generate

lemma coordinates_toCosets_iff {K : EffectiveFaltings.AbelianSetting.Ground} {m : ℕ}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety K}
    (c : A.Charts m)
    (P : A.Point (algebraMap K EffectiveFaltings.AbelianSetting.Algebraic))
    (y : Fin m → EffectiveFaltings.AbelianSetting.Algebraic) :
    (toCosetsCharts c).Coordinates P y ↔ c.Coordinates P y :=
  Iff.rfl

lemma isLawOn_toCosets_iff {F : EffectiveFaltings.AbelianSetting.Ground}
    {A : EffectiveFaltings.AbelianSetting.AbelianVariety F} {r n : ℕ}
    (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) :
    (toCosetsCharts c).IsLawOn X law ↔ c.IsLawOn X law :=
  Iff.rfl

theorem offCosetsWith_of_cosets {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (h : EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B := by
  intro g F _ A r c X m n σ law hHom hX hLaw hmnr hdegσ hdeglaw P z hCoord hPX
  exact h g F (toCosetsVariety A) r (toCosetsCharts c) X m n σ law hHom hX hLaw
    hmnr hdegσ hdeglaw P z hCoord hPX

theorem additionLawsExist_of_cosets
    (h : EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist) :
    EffectiveFaltings.AbelianSetting.AdditionLawsExist := by
  intro F _ A r c X hClosed
  exact h F (toCosetsVariety A) r (toCosetsCharts c) X hClosed

/-- Cross-archive Diophantine deduction: `EffectiveFaltingsCosets.ExplicitWith V` implies
`EffectiveFaltings.Statement` for every `V : ℕ → ℕ`, witnessing `a := jump^[5] V`. -/
theorem effectiveFaltings_of_explicitWith (V : ℕ → ℕ)
    (h : EffectiveFaltingsCosets.ExplicitWith V) :
    EffectiveFaltings.Statement := by
  rcases h with ⟨hComp, hAck, hAdd, hOff, _, _⟩
  refine ⟨⟨EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V, ?_⟩,
    additionLawsExist_of_cosets hAdd⟩
  refine ⟨hComp 5, offCosetsWith_of_cosets hOff, fun b => ?_⟩
  simpa using hAck 5 b

/-- Cross-archive top-level implication: `EffectiveFaltingsCosets.Statement` implies
`EffectiveFaltings.Statement`. -/
theorem effectiveFaltings_of_statement (h : EffectiveFaltingsCosets.Statement) :
    EffectiveFaltings.Statement :=
  effectiveFaltings_of_explicitWith _ h.1

/-- Direct Ackermann-level deduction: the first conjunct of `AckermannBounds` together with
`AdditionLawsExist` implies `EffectiveFaltings.Statement` via `computable₂_ack`. -/
theorem effectiveFaltings_of_ackermann_and_laws
    (hOff : EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5)))
    (hAdd : EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist) :
    EffectiveFaltings.Statement := by
  refine ⟨⟨fun b => ack 17 (b + 5), ?_⟩, additionLawsExist_of_cosets hAdd⟩
  have hComp : Computable (fun b : ℕ => ack 17 (b + 5)) :=
    _root_.computable₂_ack.comp (Computable.const 17)
      ((Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp)
  have hOff' : EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith
      (fun b => ack 17 (b + 5)) (fun g d => ack 17 ((g + d) + 5)) := by
    simpa only [Nat.add_assoc] using hOff
  exact ⟨hComp, offCosetsWith_of_cosets hOff', fun _ => le_rfl⟩

end EffectiveFaltingsBridge

end
