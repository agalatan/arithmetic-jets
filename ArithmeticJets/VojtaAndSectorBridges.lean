module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

section VerbatimSpecs
set_option linter.unusedVariables false
set_option linter.dupNamespace false


namespace VojtaConjecture

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

abbrev generatedField {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

end Arithmetic.VojtaInequality.EffectiveForm

end

section

universe u

namespace Arithmetic.VojtaInequality.SchemeSetting

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial

def IsRegularAt {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

end Arithmetic.VojtaInequality.SchemeSetting

end

section

noncomputable section

namespace Arithmetic.CompleteVarieties

open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
    Arithmetic.VojtaInequality.SchemeSetting

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place

variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def LiesOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place F) (v : Place k) : Prop
    :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1

end Place

def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈
      maximalIdeal R

def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) =
        maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure Variety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X)
        trivial).hom

attribute [instance] Variety.isIntegral Variety.isProper Variety.smooth Variety.algebra

namespace Variety

variable {k : Type} [Field k] (V : Variety k)

abbrev K : Type := V.X.functionField

structure Point (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def Point.value {F : Type} [Field F] [Algebra k F] (P : V.Point F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ IsRegularAt x f ∧ IsRegularAt x f⁻¹

def IsCoordinates (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, IsRegularAt x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def wedge (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def IsRegularFormAt (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, IsRegularAt x (c a)) ∧
    (∀ a i, IsRegularAt x (z a i)) ∧ ω = ∑ a, c a • wedge (z a)

variable (V) in
structure Divisor where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)

namespace Divisor

variable (D : V.Divisor)

def IsEquationOn (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)

def support : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}

def IsSection (m : ℕ) (f : V.K) : Prop := ∀ x, IsRegularAt x (f * D.eqn x ^ m)

def IsBig : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.IsSection m
      f})

def IsDivisorOf (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsRegularFormAt x (f • ω) ↔ IsRegularAt x (f * D.eqn x)

def IsCanonical : Prop := ∃ ω, D.IsDivisorOf ω

def IsNormalCrossings : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h

end Divisor

variable (V) in
def LocalHeight : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.Point F → Place
    F → ℝ

def Divisor.IsWeilFunction (D : V.Divisor) (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.IsEquationOn U
      f ∧
    IsCoordinates U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point
        F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')

namespace LocalHeight

variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)

def height : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (Place k))

def truncatedCount : ℝ := (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm)
    / finrank k F

end LocalHeight

end Variety

end Arithmetic.CompleteVarieties

end

end

section

namespace Arithmetic.CompleteVarieties

def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩

end Arithmetic.CompleteVarieties

noncomputable section

namespace Arithmetic.CompleteVarieties

open NumberField Module Arithmetic.VojtaInequality.EffectiveForm

namespace Variety

variable {k : Type} [Field k] [NumberField k] (V : Variety k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure Atlas (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  coordinates : ∀ i, IsCoordinates (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  generates : generatedField (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def Atlas.τ (𝒜 : V.Atlas q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def Atlas.Size (𝒜 : V.Atlas q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize g 𝒜.τ (𝒜.t i j)

def Atlas.IsEquation (𝒜 : V.Atlas q s) (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.IsEquationOn (𝒜.U i) f ∧ AlgOfSize g 𝒜.τ f

def Divisor.IsBigBy (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.IsSection m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ
      l.succ / σ 0

end Variety

end Arithmetic.CompleteVarieties

end

end

namespace Arithmetic.VojtaInequality.SharpForm

open Arithmetic.CompleteVarieties

def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)

end Arithmetic.VojtaInequality.SharpForm

noncomputable section

namespace Arithmetic.VojtaInequality.SharpForm

open NumberField Module Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties

def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

end Arithmetic.VojtaInequality.SharpForm

end

noncomputable section

namespace Arithmetic.TowerBounds

open NumberField Module Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties

def HasModulus {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (D :
    V.Divisor)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F) (i : Fin (q +
      1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N)

end Arithmetic.TowerBounds

end

noncomputable section

namespace Arithmetic.TowerBounds

open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm
    Arithmetic.CompleteVarieties Variety

section

variable {k : Type} [Field k] [NumberField k] {V : Variety k}

structure Data (K D A : V.Divisor) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.Atlas q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.Size g
  form : K.IsDivisorOf (φ • wedge atlas.τ) ∧ AlgOfSize g atlas.τ φ
  equations : ∀ i, atlas.IsEquation g K i (κ i) ∧ atlas.IsEquation g D i (h i) ∧ atlas.IsEquation g
      A i (a i)
  sections : A.IsBigBy m σ ∧ m ≤ g ∧ ∀ l, AlgOfSize g atlas.τ (σ l)

variable {K D A : V.Divisor} {g : ℕ}

def Data.exceptional (Δ : Data K D A g) (e : ℕ) : Set V.X :=
  K.support ∪ D.support ∪ A.support ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ IsUnitAt x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ Bounded e H ∧ ¬ IsUnitAt x (MvPolynomial.aeval
        Δ.atlas.τ H)})

def Data.IsModulus (Δ : Data K D A g) (e : ℕ) (ε : ℝ) (lK lD lA : V.LocalHeight) (N : ℕ+) : Prop :=
  HasModulus Δ.atlas K Δ.κ lK (factorial e) N ∧ HasModulus Δ.atlas D Δ.h lD (factorial e) N ∧
    HasModulus Δ.atlas A Δ.a lA (factorial e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉
        Δ.exceptional e →
      -Real.log (N : ℕ) ≤ lA.height P / finrank ℚ k)

def Inequality (lK lD lA : V.LocalHeight) (S : Finset (Place k)) (ε : ℝ) {F : Type} [Field F]
    [NumberField F]
    [Algebra k F] (P : V.Point F) (err : ℝ) : Prop :=
  lK.height P / finrank ℚ k + lD.height P / finrank ℚ k ≤
    lD.truncatedCount P S / finrank ℚ k + ε * (lA.height P / finrank ℚ k) + err

def weilTerm (S : Finset (Place k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.logNorm)

end

def logRoot (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def VojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig → (∃ g, Nonempty (Data K D A g)) ∧ ∀ (g : ℕ) (Δ :
        Data K D A g),
  (∀ e, IsClosed (Δ.exceptional e) ∧ Δ.exceptional e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ lK lD lA :
      V.LocalHeight,
    (K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ N, Δ.IsModulus (G g) ε lK
        lD lA N) ∧
  ∀ N, Δ.IsModulus (G g) ε lK lD lA N →
    ∀ (S : Finset (Place k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (B :
        ℕ),
      P.pt ∉ Δ.exceptional (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        Inequality lK lD lA S ε P (logRoot F + (B + weilTerm S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → Inequality lK lD lA S ε P
        (2 ^ B * (B + weilTerm S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F)))

def VojtaBothDegrees : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsCanonical → D.IsNormalCrossings → A.IsBig → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
    ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
      K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉
        Z →
      Inequality lK lD lA S ε P (logRoot F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.support ∪ D.support ∪ A.support ⊆ Z ∧
    ∀ (S : Finset (Place k)) (lK lD lA : V.LocalHeight),
      K.IsWeilFunction lK → D.IsWeilFunction lD → A.IsWeilFunction lA → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
      Inequality lK lD lA S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + logRoot F))

end Arithmetic.TowerBounds

end

noncomputable section

namespace Arithmetic.TowerBounds

open NumberField Module TopologicalSpace Arithmetic.VojtaInequality.EffectiveForm
    Arithmetic.CompleteVarieties Variety

open Arithmetic.VojtaInequality.SchemeSetting (IsRegularAt)

open Arithmetic.VojtaInequality.SharpForm

open Arithmetic.VojtaInequality.SchemeSetting in
def vojtaExplicit : Prop := VojtaExplicitWith fiveExponentials threeFold

def vojtaBothDegrees : Prop := VojtaBothDegrees

end Arithmetic.TowerBounds

end

def Statement : Prop :=
  Arithmetic.TowerBounds.vojtaExplicit ∧
  Arithmetic.TowerBounds.vojtaBothDegrees


end VojtaConjecture



noncomputable section
namespace PolynomialValues

namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt
      (Real.log N)

def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) →
    LandauFew f

end Arithmetic.Deduction.BinaryValues

namespace Arithmetic.Deduction.SectorPacking
open MvPolynomial Arithmetic.Deduction.BinaryValues

def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range
      (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

end Arithmetic.Deduction.SectorPacking

namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction.BinaryValues Arithmetic.Deduction.SectorPacking

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s
      t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

end Arithmetic.Deduction.AnySector

def FewValues : Prop :=
  Arithmetic.Deduction.BinaryValues.FewIfBelow

def Sectors : Prop :=
  Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking

def Statement : Prop :=
  FewValues ∧ Sectors


end PolynomialValues
end

end VerbatimSpecs

/-!
# Unconditional `VojtaExplicitWith → VojtaBothDegrees` and Polar Sector Reductions

This section establishes without `sorry` or extra axioms:
1. Monotonicity of the explicit exceptional locus `Data.exceptional Δ e` in the size cutoff `e`,
   proper closedness in `TopologicalSpace.Closeds V.X`, and the unconditional deduction
   `VojtaExplicitWith G T → VojtaBothDegrees` for arbitrary `G : ℕ → ℕ` and `T : ℕ → ℕ → ℕ`.
2. Equivalence `VojtaConjecture.Statement ↔ VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit`,
   eliminating the redundant second top-level conjunct of `VojtaConjecture.Statement`.
3. Exact polar-coordinate characterization `mem_sector_zero_arctan_iff` of
   `PolynomialValues.Arithmetic.Deduction.AnySector.sector 0 (Real.arctan α)` for `0 < α`,
   transporting `Set.BijOn` between `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` and
   `{z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector 0 (Real.arctan α)}` so that
   `AnySector.DegreeTwo` unconditionally discharges the `f.totalDegree = 2` half of
   `SectorPacking` (`sectors_iff_degreeTwo_and_not_irrational`).
-/

namespace VojtaConjecture

namespace Arithmetic.TowerBounds

open NumberField Module TopologicalSpace
  Arithmetic.VojtaInequality.EffectiveForm Arithmetic.CompleteVarieties Variety

lemma Bounded.mono {g g' : ℕ} (hg : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

lemma Data.exceptional_mono {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Data K D A g) {e e' : ℕ} (he : e ≤ e') :
    Δ.exceptional e ⊆ Δ.exceptional e' := by
  intro x hx
  rcases hx with hsupp | ((hatlas | hsigma) | ⟨H, hne, hB, hnu⟩)
  · exact Or.inl hsupp
  · exact Or.inr (Or.inl (Or.inl hatlas))
  · exact Or.inr (Or.inl (Or.inr hsigma))
  · exact Or.inr (Or.inr ⟨H, hne, Bounded.mono he hB, hnu⟩)

lemma Data.supports_subset_exceptional {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Data K D A g) (e : ℕ) :
    K.support ∪ D.support ∪ A.support ⊆ Δ.exceptional e :=
  Set.subset_union_left

/-- Package `Δ.exceptional e` into `TopologicalSpace.Closeds V.X` given closedness. -/
def Data.exceptionalCloseds {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Data K D A g) (e : ℕ)
    (hcl : IsClosed (Δ.exceptional e)) : Closeds V.X :=
  ⟨Δ.exceptional e, hcl⟩

lemma Data.exceptionalCloseds_ne_top {k : Type} [Field k] [NumberField k] {V : Variety k}
    {K D A : V.Divisor} {g : ℕ} (Δ : Data K D A g) (e : ℕ)
    (hcl : IsClosed (Δ.exceptional e)) (hne : Δ.exceptional e ≠ Set.univ) :
    Δ.exceptionalCloseds e hcl ≠ ⊤ := by
  intro htop
  apply hne
  have hcoe := congrArg (fun Z : Closeds V.X => (Z : Set V.X)) htop
  exact hcoe

lemma Inequality.mono_err {k : Type} [Field k] [NumberField k] {V : Variety k}
    {lK lD lA : V.LocalHeight} {S : Finset (Place k)} {ε : ℝ}
    {F : Type} [Field F] [NumberField F] [Algebra k F] {P : V.Point F}
    {err err' : ℝ} (herr : err ≤ err') (h : Inequality lK lD lA S ε P err) :
    Inequality lK lD lA S ε P err' := by
  unfold Inequality at h ⊢
  linarith

/-- For arbitrary parameter families `G : ℕ → ℕ` and `T : ℕ → ℕ → ℕ`, the explicit scheme-level
Vojta inequality `VojtaExplicitWith G T` unconditionally implies the qualitative two-regime
formulation `VojtaBothDegrees` (both fixed relative degree and all degrees). -/
theorem vojtaBothDegrees_of_vojtaExplicitWith (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (hExp : VojtaExplicitWith G T) : VojtaBothDegrees := by
  intro k hFk hNFk V K D A hK hD hA ε hε
  obtain ⟨⟨g, ⟨Δ⟩⟩, hΔ⟩ := hExp k V K D A hK hD hA
  obtain ⟨hExc, hEps⟩ := hΔ g Δ
  refine ⟨?_, ?_⟩
  · intro r
    set B := T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊
    set e := max (G g) B
    let Z : Closeds V.X := Δ.exceptionalCloseds e (hExc e).1
    refine ⟨Z, Δ.exceptionalCloseds_ne_top e (hExc e).1 (hExc e).2,
      Δ.supports_subset_exceptional e, ?_⟩
    intro S lK lD lA hlK hlD hlA
    obtain ⟨N, hN⟩ := (hEps ε hε lK lD lA).1 hlK hlD hlA
    refine ⟨(B : ℝ) + weilTerm S ε N, ?_⟩
    intro F hFF hNFF hAkF hr P hP
    exact (((hEps ε hε lK lD lA).2 N hN S F P B hP).1 r hr rfl)
  · set B := T g ⌊ε⁻¹⌋₊
    set e := max (G g) B
    let Z : Closeds V.X := Δ.exceptionalCloseds e (hExc e).1
    refine ⟨Z, B, Δ.exceptionalCloseds_ne_top e (hExc e).1 (hExc e).2,
      Δ.supports_subset_exceptional e, ?_⟩
    intro S lK lD lA hlK hlD hlA
    obtain ⟨N, hN⟩ := (hEps ε hε lK lD lA).1 hlK hlD hlA
    refine ⟨(2 : ℝ) ^ B * ((B : ℝ) + weilTerm S ε N), ?_⟩
    intro F hFF hNFF hAkF P hP
    exact (((hEps ε hε lK lD lA).2 N hN S F P B hP).2 rfl)

theorem vojtaExplicit_imp_vojtaBothDegrees (h : vojtaExplicit) : vojtaBothDegrees :=
  vojtaBothDegrees_of_vojtaExplicitWith _ _ h

end Arithmetic.TowerBounds

/-- Unconditional elimination of the second top-level conjunct `vojtaBothDegrees` from
`VojtaConjecture.Statement`. -/
theorem vojtaConjecture_statement_iff :
    Statement ↔ Arithmetic.TowerBounds.vojtaExplicit :=
  ⟨fun h => h.1, fun h => ⟨h, Arithmetic.TowerBounds.vojtaExplicit_imp_vojtaBothDegrees h⟩⟩

end VojtaConjecture

namespace PolynomialValues

section PolarSectorReduction

open MvPolynomial Arithmetic.Deduction.SectorPacking Arithmetic.Deduction.AnySector

/-- Exact Cartesian characterization of the polar sector `sector 0 (Real.arctan α)` for `0 < α`. -/
theorem mem_sector_zero_arctan_iff {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    (x, y) ∈ sector 0 (Real.arctan α) ↔ 0 ≤ x ∧ 0 ≤ y ∧ y ≤ α * x := by
  constructor
  · rintro ⟨r, θ, hr, hθ0, hθα, hxy⟩
    have hxy1 : x = r * Real.cos θ := (Prod.mk.inj hxy).1
    have hxy2 : y = r * Real.sin θ := (Prod.mk.inj hxy).2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt hθα (Real.arctan_lt_pi_div_two α)
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
    have htan : Real.tan θ ≤ α := by
      have harc : Real.arctan (Real.tan θ) = θ :=
        Real.arctan_tan (by linarith) hθ_lt
      exact Real.arctan_le_arctan_iff.mp (by simpa only [harc] using hθα)
    have hsin_le : Real.sin θ ≤ α * Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos] at htan
      exact (div_le_iff₀ hcos).mp htan
    refine ⟨?_, ?_, ?_⟩
    · rw [hxy1]; exact mul_nonneg hr hcos.le
    · rw [hxy2]; exact mul_nonneg hr hsin
    · rw [hxy1, hxy2]
      calc
        r * Real.sin θ ≤ r * (α * Real.cos θ) := mul_le_mul_of_nonneg_left hsin_le hr
        _ = α * (r * Real.cos θ) := by ring
  · rintro ⟨hx, hy, hyx⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have hy0 : y = 0 := le_antisymm (by simpa using hyx) hy
      subst hy0
      refine ⟨0, 0, le_rfl, le_rfl, (Real.arctan_pos.mpr hα).le, ?_⟩
      simp
    · set u := y / x
      have hu0 : 0 ≤ u := div_nonneg hy hx_pos.le
      have huα : u ≤ α := (div_le_iff₀ hx_pos).mpr hyx
      set s := Real.sqrt (1 + u ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      refine ⟨x * s, Real.arctan u, mul_nonneg hx_pos.le hs_pos.le,
        Real.arctan_nonneg.mpr hu0, Real.arctan_le_arctan_iff.mpr huα, ?_⟩
      rw [Real.cos_arctan, Real.sin_arctan]
      have h1 : x * s * (1 / √(1 + u ^ 2)) = x := by
        change x * s * (1 / s) = x
        rw [mul_assoc, mul_one_div_cancel hs_ne, mul_one]
      have h2 : x * s * (u / √(1 + u ^ 2)) = y := by
        change x * s * (u / s) = y
        have hxs : x * s * (u / s) = x * u := by
          rw [mul_assoc, mul_div_cancel₀ u hs_ne]
        rw [hxs]
        exact mul_div_cancel₀ y hx_ne
      exact Prod.ext h1.symm h2.symm

lemma int_pair_mem_sector_zero_arctan_iff {α : ℝ} (hα : 0 < α) (w : ℤ × ℤ) :
    ((w.1 : ℝ), (w.2 : ℝ)) ∈ sector 0 (Real.arctan α) ↔
      0 ≤ w.1 ∧ 0 ≤ w.2 ∧ (w.2 : ℝ) ≤ α * (w.1 : ℝ) := by
  rw [mem_sector_zero_arctan_iff hα]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩

lemma bijOn_int_sector_of_nat_cone {α : ℝ} (hα : 0 < α) (f : MvPolynomial (Fin 2) ℝ)
    (hBij : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) :
    Set.BijOn (fun w : ℤ × ℤ => eval ![(w.1 : ℝ), (w.2 : ℝ)] f)
      {w | ((w.1 : ℝ), (w.2 : ℝ)) ∈ sector 0 (Real.arctan α)}
      (Set.range (Nat.cast : ℕ → ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hw
    obtain ⟨hx, hy, hxy⟩ := (int_pair_mem_sector_zero_arctan_iff hα (x, y)).mp hw
    lift x to ℕ using hx with a
    lift y to ℕ using hy with b
    have hab : (a, b) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := by
      change (b : ℝ) ≤ α * (a : ℝ)
      exact_mod_cast hxy
    have hmap := hBij.mapsTo hab
    have hca : ((a : ℤ) : ℝ) = (a : ℝ) := Int.cast_natCast a
    have hcb : ((b : ℤ) : ℝ) = (b : ℝ) := Int.cast_natCast b
    rw [hca, hcb]
    exact hmap
  · rintro ⟨x₁, y₁⟩ hw₁ ⟨x₂, y₂⟩ hw₂ heq
    obtain ⟨hx₁, hy₁, hα₁⟩ := (int_pair_mem_sector_zero_arctan_iff hα (x₁, y₁)).mp hw₁
    obtain ⟨hx₂, hy₂, hα₂⟩ := (int_pair_mem_sector_zero_arctan_iff hα (x₂, y₂)).mp hw₂
    lift x₁ to ℕ using hx₁ with a₁
    lift y₁ to ℕ using hy₁ with b₁
    lift x₂ to ℕ using hx₂ with a₂
    lift y₂ to ℕ using hy₂ with b₂
    rw [Int.cast_natCast a₁, Int.cast_natCast b₁,
      Int.cast_natCast a₂, Int.cast_natCast b₂] at heq
    have hm₁ : (a₁, b₁) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := hα₁
    have hm₂ : (a₂, b₂) ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := hα₂
    have hinj := hBij.injOn hm₁ hm₂ heq
    rcases Prod.mk.inj hinj with ⟨rfl, rfl⟩
    rfl
  · intro y hy
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hBij.surjOn hy
    refine ⟨((a : ℤ), (b : ℤ)), ?_, ?_⟩
    · exact (int_pair_mem_sector_zero_arctan_iff hα ((a : ℤ), (b : ℤ))).mpr
        ⟨Nat.cast_nonneg a, Nat.cast_nonneg b, by
          rw [Int.cast_natCast a, Int.cast_natCast b]
          exact hab⟩
    · dsimp only
      rw [Int.cast_natCast a, Int.cast_natCast b]

/-- `AnySector.DegreeTwo` unconditionally discharges the `f.totalDegree = 2` conclusion of
`SectorPacking` for every positive slope `α > 0`. -/
theorem degreeTwo_imp_sectorPacking_totalDegree (hDeg : DegreeTwo)
    (α : ℝ) (f : MvPolynomial (Fin 2) ℝ) (hα : 0 < α)
    (hBij : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) :
    f.totalDegree = 2 :=
  hDeg 0 (Real.arctan α) f (Real.arctan_pos.mpr hα) (bijOn_int_sector_of_nat_cone hα f hBij)

/-- Equivalence reducing `PolynomialValues.Sectors` (`DegreeTwo ∧ SectorPacking`) to
`DegreeTwo` plus rational slope (`¬ Irrational α`) of sector bijections. -/
theorem sectors_iff_degreeTwo_and_not_irrational :
    Sectors ↔
      DegreeTwo ∧
      ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
        Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
          {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
        ¬ Irrational α := by
  unfold Sectors SectorPacking
  constructor
  · rintro ⟨hDeg, hPack⟩
    exact ⟨hDeg, fun α f hα hBij => (hPack α f hα hBij).2⟩
  · rintro ⟨hDeg, hRat⟩
    refine ⟨hDeg, fun α f hα hBij => ?_⟩
    exact ⟨degreeTwo_imp_sectorPacking_totalDegree hDeg α f hα hBij, hRat α f hα hBij⟩

end PolarSectorReduction

end PolynomialValues

end
