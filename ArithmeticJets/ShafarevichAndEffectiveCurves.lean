module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section


namespace ShafarevichVarieties

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces

def IsSmoothForm {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k), eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i
      F) = 0) → x = 0

def subst {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n)
    A) :
    MvPolynomial (Fin n) A := aeval (fun i => ∑ j, C (g i j) * X j) F

end SmoothHypersurfaces

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace SmoothHypersurfaces.Quantitative

def GoodReduction {n : ℕ} {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (F : MvPolynomial (Fin n) K) : Prop := ∃ (a : Kˣ) (g : GL (Fin n) K)
  (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
    map (v.valuation K).valuationSubring.subtype F₀ = C (a : K) * subst g.val F ∧ IsSmoothForm F₀

end SmoothHypersurfaces.Quantitative

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces.EffectiveCase

def cond {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|

def Szpiro : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K]
    [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K), F.IsHomogeneous d →
  (∀ v ∉ S, Quantitative.GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
    Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤ (2 * finrank ℚ K) ^ G (n + d) * cond S

def Count : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K]
    [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (MvPolynomial (Fin n) K),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond S) ∧ ∀ F : MvPolynomial (Fin n) K,
      F.IsHomogeneous d →
    (∀ v ∉ S, Quantitative.GoodReduction v F) → ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst
        g.val F ∈ T

end SmoothHypersurfaces.EffectiveCase

end

noncomputable section

namespace BirationalTypes

open MvPolynomial

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z
      ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z
        i)

end forms

end BirationalTypes

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace ProjectiveVarieties

variable {N : ℕ} {A : Type} [CommRing A]

def IsSaturated (I : Ideal (MvPolynomial (Fin N) A)) (f : MvPolynomial (Fin N) A) : Prop := ∀ l, ∃ e
    : ℕ, X l ^ e * f ∈ I

def tangent (I : Ideal (MvPolynomial (Fin N) A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)
    : Set (Fin N → k) :=
  {w | ∀ f ∈ I, ∑ i, eval₂ φ x (pderiv i f) * w i = 0}

def move (g : GL (Fin N) A) (I : Ideal (MvPolynomial (Fin N) A)) : Ideal (MvPolynomial (Fin N) A) :=
  Ideal.span (SmoothHypersurfaces.subst g.val '' I)

end ProjectiveVarieties

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase

namespace ProjectiveVarieties.SmoothCase

variable {N : ℕ} {A : Type} [CommRing A]

structure IsSmooth (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0)
      →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent I φ x

end ProjectiveVarieties.SmoothCase

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase
    ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.BirationalCase

variable {N : ℕ} {K : Type} [Field K]

def IsFunctionField (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin
    N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def Birational (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), IsFunctionField (I.map (map
      (algebraMap K L))) x ∧
    IsFunctionField (J.map (map (algebraMap K L))) x'

end ProjectiveVarieties.BirationalCase

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase
    ProjectiveVarieties.BirationalCase

namespace ProjectiveVarieties.FieldCase

variable {N : ℕ}

def Smooth {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent I φ x

def GoodOutside {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, Smooth n ((move g I).comap (map (v.valuation
      K).valuationSubring.subtype))

def IsGeneral {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d})
      f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x →
        BirationalTypes.GeneralType K R

end ProjectiveVarieties.FieldCase

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase
    ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase

namespace ProjectiveVarieties.GeneralTypeCase

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def Local (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K)
    (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g /
      x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def SameModel (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → Local K x O = Local K x' O

def Generate (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n →
    Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i,
      BirationalTypes.Regular D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ Local
        K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def Isomorphic (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ :
    Algebra K R)
  (x x' : Fin N → R), IsFunctionField I x ∧ IsFunctionField J x' ∧ SameModel K x x'

def IsCanonicallyPolarised (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d})
      f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ ∧ SameModel K x ψ

def IsMinimalSurface (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := IsGeneral 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → ∃ (r : ℕ) (ψ : Fin r →
      R), Generate K 2 x ψ

def IsRigid (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsCanonicallyPolarised n d I ∨ n = 2 ∧ IsMinimalSurface d I

end ProjectiveVarieties.GeneralTypeCase

end

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase
    ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase
    ProjectiveVarieties.GeneralTypeCase

namespace ProjectiveVarieties.GeneralCase

def General : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), IsGeneral n d I → GoodOutside n S I → ∃ (L R : Type) (_ :
      Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin
        (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField (I.map (map (algebraMap K
        L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧
          χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond S) ∧
    ∀ I, IsGeneral n d I → GoodOutside n S I → ∃ J ∈ T, Birational K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond S) ∧
    ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Isomorphic I J

end ProjectiveVarieties.GeneralCase

end

def Hypersurfaces : Prop :=
  SmoothHypersurfaces.EffectiveCase.Count ∧ SmoothHypersurfaces.EffectiveCase.Szpiro

def Varieties : Prop :=
  ProjectiveVarieties.GeneralCase.General

def Statement : Prop :=
  Hypersurfaces ∧ Varieties


end ShafarevichVarieties



namespace EffectiveShafarevich

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain IntermediateField Module AbcStatement

def HasPlaneModel (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B
    : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, absoluteLogHeight (G.coeff m)
        ≤ B

def conductorSize (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

end Arithmetic.CurveReduction

end

noncomputable section

namespace Arithmetic

open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of
    R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve

attribute [instance] smooth proper integral

variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

def HasGoodReduction (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i
    : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

open NumberField IsDedekindDomain

def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (S : Finset
    (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring

end SmoothCurve

end Arithmetic

end

namespace Arithmetic.SmoothCurve

open CurveReduction Module NumberField IsDedekindDomain IntermediateField Filter

def SmallModel (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus → C.IsGoodOutside S →
    HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.SmoothCurve.SmallModel (fun b => ack 28 (b + 5))


end EffectiveShafarevich

/-!
# Structural Bridges for `ShafarevichVarieties` and Northcott Finiteness for `EffectiveShafarevich`

This section establishes without `sorry` or extra axioms:
1. **Conductor lower bounds & `Szpiro`/`Count` witness monotonicity (`ShafarevichVarieties`):**
   `1 ≤ cond S` (`one_le_cond`) and `0 < cond S` (`cond_pos`) unconditionally for every number field
   `K` and finite set of places `S`, together with monotonicity of `Szpiro` and `Count` witnesses
   in the exponent growth function `G`.
2. **Model, isomorphism, and birational equivalence bridges (`ShafarevichVarieties`):**
   Reflexivity, symmetry, and transitivity of `SameModel`; symmetry (and function-field reflexivity)
   of `Isomorphic` and `Birational`; the ground-field deduction `Isomorphic I J → Birational K I J`
   (`isomorphic_imp_birational`); `IsMinimalSurface d I → IsGeneral 2 d I ∧ IsRigid 2 d I`; and
   zero-loss transfer of rigid isomorphism finiteness to birational finiteness on `IsRigid` (hence
   on `IsGeneral n d I ∧ IsRigid n d I` and on `IsMinimalSurface d I`) using the identical finite
   witness set `T`.
3. **Effective-to-qualitative Shafarevich deduction via Northcott (`EffectiveShafarevich`):**
   `1 ≤ conductorSize F S` (`one_le_conductorSize`), `HasPlaneModel.mono`, `SmallModel.mono`,
   primitive recursiveness and computability of `fun b => ack 28 (b + 5)`, nonnegativity of
   `AbcStatement.absoluteLogHeight`, unconditional Northcott finiteness of bivariate polynomials
   over any number field `F` with bounded total degree and bounded coefficient height sum
   (`finite_bivariate_of_totalDegree_and_height_le`), and the resulting qualitative Shafarevich
   birational plane-model finiteness theorems (`qualitative_shafarevich_of_smallModel`,
   `qualitative_shafarevich_fixed_genus_of_smallModel`, and `qualitative_shafarevich_of_statement`).
-/

namespace ShafarevichVarieties

section StructuralAndBirationalBridges

open MvPolynomial NumberField IsDedekindDomain Module
  SmoothHypersurfaces SmoothHypersurfaces.Quantitative SmoothHypersurfaces.EffectiveCase
  ProjectiveVarieties ProjectiveVarieties.SmoothCase ProjectiveVarieties.BirationalCase
  ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase
  ProjectiveVarieties.GeneralCase

lemma log_absNorm_nonneg {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  have hmem : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot
  have hpos : 0 < Ideal.absNorm v.asIdeal :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr hmem
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hpos
  exact Real.log_nonneg h1

lemma log_abs_discr_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have h1z : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
  have h1r : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by exact_mod_cast h1z
  exact Real.log_nonneg h1r

/-- Unconditional conductor lower bound `1 ≤ EffectiveCase.cond S` for every number field `K`
and `S`. -/
theorem one_le_cond {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    1 ≤ EffectiveCase.cond S := by
  unfold EffectiveCase.cond
  have hsum : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_nonneg fun v _ => log_absNorm_nonneg v
  have hdiscr : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := log_abs_discr_nonneg K
  linarith

theorem cond_pos {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    0 < EffectiveCase.cond S :=
  lt_of_lt_of_le zero_lt_one (one_le_cond S)

/-- Pointwise body of `SmoothHypersurfaces.EffectiveCase.Szpiro` for a fixed growth function `G`. -/
def SzpiroWith (G : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K),
    F.IsHomogeneous d → (∀ v ∉ S, GoodReduction v F) →
    ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      Height.logHeight₁ ((C (a : K) * subst g.val F).coeff α) ≤
        (2 * finrank ℚ K) ^ G (n + d) * EffectiveCase.cond S

/-- Pointwise body of `SmoothHypersurfaces.EffectiveCase.Count` for a fixed growth function `G`. -/
def CountWith (G : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))),
    ∃ T : Finset (MvPolynomial (Fin n) K),
      (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * EffectiveCase.cond S) ∧
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
        (∀ v ∉ S, GoodReduction v F) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), C (a : K) * subst g.val F ∈ T

theorem szpiro_iff_exists_szpiroWith :
    Szpiro ↔ ∃ G : ℕ → ℕ, Computable G ∧ SzpiroWith G :=
  Iff.rfl

theorem count_iff_exists_countWith :
    Count ↔ ∃ G : ℕ → ℕ, Computable G ∧ CountWith G :=
  Iff.rfl

lemma two_mul_finrank_pow_mono (K : Type) [Field K] [NumberField K]
    {a b : ℕ} (hab : a ≤ b) :
    (2 * (finrank ℚ K : ℝ)) ^ a ≤ (2 * (finrank ℚ K : ℝ)) ^ b := by
  have hpos : 0 < finrank ℚ K := Module.finrank_pos
  have hbase : 1 ≤ 2 * finrank ℚ K := by omega
  have hnat : (2 * finrank ℚ K) ^ a ≤ (2 * finrank ℚ K) ^ b :=
    Nat.pow_le_pow_right hbase hab
  exact_mod_cast hnat

theorem SzpiroWith.mono {G₁ G₂ : ℕ → ℕ} (hG : ∀ m, G₁ m ≤ G₂ m)
    (h : SzpiroWith G₁) : SzpiroWith G₂ := by
  intro n d hd K _ _ S F hHom hGood
  obtain ⟨a, g, hbound⟩ := h n d hd K S F hHom hGood
  refine ⟨a, g, fun α => (hbound α).trans ?_⟩
  have hpow := two_mul_finrank_pow_mono K (hG (n + d))
  have hcond : 0 ≤ EffectiveCase.cond S := (cond_pos S).le
  exact mul_le_mul_of_nonneg_right hpow hcond

theorem CountWith.mono {G₁ G₂ : ℕ → ℕ} (hG : ∀ m, G₁ m ≤ G₂ m)
    (h : CountWith G₁) : CountWith G₂ := by
  intro n d hd K _ _ S
  obtain ⟨T, hcard, hmem⟩ := h n d hd K S
  refine ⟨T, hcard.trans ?_, hmem⟩
  apply Real.exp_le_exp.mpr
  have hpow := two_mul_finrank_pow_mono K (hG (n + d))
  have hcond : 0 ≤ EffectiveCase.cond S := (cond_pos S).le
  exact mul_le_mul_of_nonneg_right hpow hcond

/-- `SameModel` is reflexive. -/
theorem SameModel.refl (K : Type) {N : ℕ} {R : Type} [Field K] [Field R] [Algebra K R]
    (x : Fin N → R) : SameModel K x x :=
  fun _ _ => rfl

/-- `SameModel` is symmetric. -/
theorem SameModel.symm {K : Type} {N N' : ℕ} {R : Type} [Field K] [Field R] [Algebra K R]
    {x : Fin N → R} {x' : Fin N' → R} (h : SameModel K x x') :
    SameModel K x' x :=
  fun O hO => (h O hO).symm

/-- `SameModel` is transitive across arbitrary ambient projective dimensions `N₁, N₂, N₃`. -/
theorem SameModel.trans {K : Type} {N₁ N₂ N₃ : ℕ} {R : Type} [Field K] [Field R] [Algebra K R]
    {x₁ : Fin N₁ → R} {x₂ : Fin N₂ → R} {x₃ : Fin N₃ → R}
    (h₁₂ : SameModel K x₁ x₂) (h₂₃ : SameModel K x₂ x₃) :
    SameModel K x₁ x₃ :=
  fun O hO => (h₁₂ O hO).trans (h₂₃ O hO)

/-- `Isomorphic` is symmetric. -/
theorem Isomorphic.symm {N : ℕ} {K : Type} [Field K]
    {I J : Ideal (MvPolynomial (Fin N) K)} (h : Isomorphic I J) :
    Isomorphic J I := by
  rcases h with ⟨R, hFR, hAR, x, x', hI, hJ, hSame⟩
  exact ⟨R, hFR, hAR, x', x, hJ, hI, SameModel.symm hSame⟩

/-- Any ideal admitting a function-field tuple `(R, x)` satisfies `Isomorphic I I`. -/
theorem Isomorphic.refl_of_isFunctionField {N : ℕ} {K : Type} [Field K]
    {I : Ideal (MvPolynomial (Fin N) K)} {R : Type} [Field R] [Algebra K R]
    {x : Fin N → R} (hx : IsFunctionField I x) :
    Isomorphic I I :=
  ⟨R, inferInstance, inferInstance, x, x, hx, hx, SameModel.refl K x⟩

/-- `Birational L` is symmetric for every extension `L / K`. -/
theorem Birational.symm {N : ℕ} {K : Type} [Field K] (L : Type) [Field L] [Algebra K L]
    {I J : Ideal (MvPolynomial (Fin N) K)} (h : Birational L I J) :
    Birational L J I := by
  rcases h with ⟨R, hFR, hAR, x, x', hI, hJ⟩
  exact ⟨R, hFR, hAR, x', x, hJ, hI⟩

/-- Any ideal whose base change to `L` admits a function-field tuple satisfies
`Birational L I I`. -/
theorem Birational.refl_of_isFunctionField {N : ℕ} {K : Type} [Field K]
    (L : Type) [Field L] [Algebra K L] {I : Ideal (MvPolynomial (Fin N) K)}
    {R : Type} [Field R] [Algebra L R] {x : Fin N → R}
    (hx : IsFunctionField (I.map (map (algebraMap K L))) x) :
    Birational L I I :=
  ⟨R, inferInstance, inferInstance, x, x, hx, hx⟩

lemma ideal_map_mvPolynomial_algebraMap_self {N : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin N) K)) :
    I.map (map (algebraMap K K)) = I := by
  have hφ : ∀ f : MvPolynomial (Fin N) K, map (algebraMap K K) f = f := by
    intro f
    ext m
    simp [MvPolynomial.coeff_map]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (fun f hf => ?_)
  · change map (algebraMap K K) f ∈ I
    rwa [hφ]
  · rw [← hφ f]
    exact Ideal.mem_map_of_mem _ hf

/-- `Isomorphic I J` unconditionally implies `Birational K I J` over the ground field `K`. -/
theorem isomorphic_imp_birational {N : ℕ} {K : Type} [Field K]
    {I J : Ideal (MvPolynomial (Fin N) K)} (h : Isomorphic I J) :
    Birational K I J := by
  rcases h with ⟨R, hFR, hAR, x, x', hI, hJ, _⟩
  rw [← ideal_map_mvPolynomial_algebraMap_self I] at hI
  rw [← ideal_map_mvPolynomial_algebraMap_self J] at hJ
  exact ⟨R, hFR, hAR, x, x', hI, hJ⟩

/-- Every minimal surface of degree parameter `d` is simultaneously `IsGeneral 2 d` and
`IsRigid 2 d`. -/
theorem isMinimalSurface_imp_general_and_rigid {N d : ℕ} {K : Type} [Field K]
    {I : Ideal (MvPolynomial (Fin N) K)} (h : IsMinimalSurface d I) :
    IsGeneral 2 d I ∧ IsRigid 2 d I :=
  ⟨h.1, Or.inr ⟨rfl, h⟩⟩

/-- Zero-loss transfer from rigid isomorphism finiteness to birational finiteness: any finite
template `T` covering `(IsRigid n d, GoodOutside n S)` up to `Isomorphic` covers the same locus
(and in particular `IsGeneral n d I ∧ IsRigid n d I`) up to `Birational K` with the identical
finite set `T` and identical cardinality bound. -/
theorem birational_finset_of_rigid_isomorphic {N n d : ℕ} {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {T : Finset (Ideal (MvPolynomial (Fin N) K))} {B : ℝ}
    (hcard : (T.card : ℝ) ≤ B)
    (hIso : ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Isomorphic I J) :
    (T.card : ℝ) ≤ B ∧
      ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Birational K I J := by
  refine ⟨hcard, fun I hRig hGood => ?_⟩
  obtain ⟨J, hJT, hIJ⟩ := hIso I hRig hGood
  exact ⟨J, hJT, isomorphic_imp_birational hIJ⟩

/-- Specialization of `birational_finset_of_rigid_isomorphic` to minimal surfaces (`n = 2`). -/
theorem minimalSurface_birational_of_rigid_isomorphic {N d : ℕ}
    {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {T : Finset (Ideal (MvPolynomial (Fin N) K))} {B : ℝ}
    (hcard : (T.card : ℝ) ≤ B)
    (hIso : ∀ I, IsRigid 2 d I → GoodOutside 2 S I → ∃ J ∈ T, Isomorphic I J) :
    (T.card : ℝ) ≤ B ∧
      ∀ I, IsMinimalSurface d I → GoodOutside 2 S I → ∃ J ∈ T, Birational K I J := by
  refine ⟨hcard, fun I hMin hGood => ?_⟩
  exact (birational_finset_of_rigid_isomorphic hcard hIso).2 I
    (isMinimalSurface_imp_general_and_rigid hMin).2 hGood

end StructuralAndBirationalBridges

end ShafarevichVarieties

namespace EffectiveShafarevich

section NorthcottAndCurveFiniteness

open NumberField IsDedekindDomain IntermediateField Height Module MvPolynomial
  AbcStatement Arithmetic Arithmetic.CurveReduction Arithmetic.SmoothCurve

/-- Unconditional lower bound `1 ≤ conductorSize F S` for every number field `F` and `S`. -/
theorem one_le_conductorSize (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 ≤ conductorSize F S := by
  unfold conductorSize
  have hsum : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => ShafarevichVarieties.log_absNorm_nonneg l
  have hdeg : (0 : ℝ) < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdiv : 0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / (finrank ℚ F : ℝ) :=
    div_nonneg hsum hdeg.le
  have hdiscr : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    ShafarevichVarieties.log_abs_discr_nonneg F
  linarith

theorem conductorSize_pos (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < conductorSize F S :=
  lt_of_lt_of_le zero_lt_one (one_le_conductorSize F S)

theorem HasPlaneModel.mono {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [Algebra F K] {n n' : ℕ} {B B' : ℝ}
    (hn : n ≤ n') (hB : B ≤ B') (h : HasPlaneModel F K n B) :
    HasPlaneModel F K n' B' := by
  rcases h with ⟨z, G, hadj, hirr, haeval, hdeg, hht⟩
  exact ⟨z, G, hadj, hirr, haeval, hdeg.trans hn, hht.trans hB⟩

theorem SmallModel.mono {A₁ A₂ : ℕ → ℕ} (hA : ∀ b, A₁ b ≤ A₂ b)
    (h : SmallModel A₁) : SmallModel A₂ := by
  intro F _ _ C S hgen hgood
  refine HasPlaneModel.mono le_rfl ?_ (h F C S hgen hgood)
  have hAR : (A₁ (C.genus + finrank ℚ F) : ℝ) ≤ (A₂ (C.genus + finrank ℚ F) : ℝ) := by
    exact_mod_cast hA (C.genus + finrank ℚ F)
  exact mul_le_mul_of_nonneg_right hAR (conductorSize_pos F S).le

/-- The Ackermann growth function `b ↦ ack 28 (b + 5)` in `EffectiveShafarevich.Statement` is
computable. -/
theorem computable_ack28_shift : Computable (fun b : ℕ => ack 28 (b + 5)) :=
  _root_.computable₂_ack.comp (Computable.const 28)
    ((Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp)

/-- Actually `b ↦ ack 28 (b + 5)` is even primitive recursive, since each fixed section `ack m`
of the Ackermann function is primitive recursive! Let's prove `primrec_ack_section` as a bonus! -/
lemma primrec_ack_section : ∀ m : ℕ, Primrec (ack m)
  | 0 => (Primrec.nat_add.comp Primrec.id (Primrec.const 1)).of_eq fun n => (ack_zero n).symm
  | m + 1 => by
    have ih := primrec_ack_section m
    have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) (ack m 1) (fun _ acc => ack m acc)) :=
      Primrec.nat_rec₁ (ack m 1) (ih.comp Primrec.snd)
    refine hrec.of_eq fun n => ?_
    induction n with
    | zero => simp
    | succ n ihn => simp [ihn]

theorem primrec_ack28_shift : Primrec (fun b : ℕ => ack 28 (b + 5)) :=
  (primrec_ack_section 28).comp (Primrec.nat_add.comp Primrec.id (Primrec.const 5))

lemma absoluteLogHeight_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ absoluteLogHeight x := by
  unfold absoluteLogHeight
  exact div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg (finrank ℚ F))

@[simp]
lemma absoluteLogHeight_zero (F : Type) [Field F] [NumberField F] :
    absoluteLogHeight (0 : F) = 0 := by
  simp [absoluteLogHeight]

lemma coeff_absoluteLogHeight_le_max {F : Type} [Field F] [NumberField F]
    {σ : Type} {G : MvPolynomial σ F} {B : ℝ}
    (hB : ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B) (m : σ →₀ ℕ) :
    absoluteLogHeight (G.coeff m) ≤ max B 0 := by
  by_cases hm : m ∈ G.support
  · have hle : absoluteLogHeight (G.coeff m) ≤
        ∑ a ∈ G.support, absoluteLogHeight (G.coeff a) :=
      Finset.single_le_sum (fun a _ => absoluteLogHeight_nonneg (G.coeff a)) hm
    exact (hle.trans hB).trans (le_max_left B 0)
  · have hzero : G.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hzero, absoluteLogHeight_zero]
    exact le_max_right B 0

lemma coeff_logHeight₁_le_of_sum_le {F : Type} [Field F] [NumberField F]
    {σ : Type} {G : MvPolynomial σ F} {B : ℝ}
    (hB : ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B) (m : σ →₀ ℕ) :
    logHeight₁ (G.coeff m) ≤ (finrank ℚ F : ℝ) * max B 0 := by
  have habs := coeff_absoluteLogHeight_le_max hB m
  unfold absoluteLogHeight at habs
  have hdeg : (0 : ℝ) < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hmul := (div_le_iff₀ hdeg).mp habs
  linarith

lemma fin2_finsupp_sum_eq (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma coeff_eq_zero_of_totalDegree_le {F : Type} [Field F]
    {G : MvPolynomial (Fin 2) F} {N : ℕ} (hdeg : G.totalDegree ≤ N)
    {m : Fin 2 →₀ ℕ} (hm : ¬ (m 0 ≤ N ∧ m 1 ≤ N)) :
    G.coeff m = 0 := by
  by_contra hne
  have hsupp : m ∈ G.support := MvPolynomial.mem_support_iff.mpr hne
  have htot : m.sum (fun _ e => e) ≤ G.totalDegree := MvPolynomial.le_totalDegree hsupp
  rw [fin2_finsupp_sum_eq] at htot
  have hle : m 0 + m 1 ≤ N := htot.trans hdeg
  exact hm ⟨by omega, by omega⟩

/-- Unconditional Northcott finiteness of bivariate polynomials over any number field `F` with
bounded total degree `≤ N` and bounded coefficient `absoluteLogHeight` sum `≤ B`. -/
theorem finite_bivariate_of_totalDegree_and_height_le
    (F : Type) [Field F] [NumberField F] (N : ℕ) (B : ℝ) :
    {G : MvPolynomial (Fin 2) F |
      G.totalDegree ≤ N ∧ ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B}.Finite := by
  let M : ℝ := (finrank ℚ F : ℝ) * max B 0
  let C : Set F := {x : F | logHeight₁ x ≤ M}
  have hC_fin : C.Finite := NumberField.finite_setOfPred_logHeight₁_le F M
  have : Finite C := hC_fin.to_subtype
  let S : Set (MvPolynomial (Fin 2) F) :=
    {G | G.totalDegree ≤ N ∧ ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B}
  let mkMonom : Fin (N + 1) × Fin (N + 1) → (Fin 2 →₀ ℕ) :=
    fun p => Finsupp.equivFunOnFinite.symm ![p.1.1, p.2.1]
  let Φ : S → (Fin (N + 1) × Fin (N + 1) → C) :=
    fun G p => ⟨G.1.coeff (mkMonom p), coeff_logHeight₁_le_of_sum_le G.2.2 (mkMonom p)⟩
  have hΦ_inj : Function.Injective Φ := by
    intro G₁ G₂ hEq
    apply Subtype.ext
    ext m
    by_cases hm : m 0 ≤ N ∧ m 1 ≤ N
    · let p : Fin (N + 1) × Fin (N + 1) :=
        (⟨m 0, Nat.lt_succ_of_le hm.1⟩, ⟨m 1, Nat.lt_succ_of_le hm.2⟩)
      have hmk : mkMonom p = m := by
        ext i
        fin_cases i <;> simp [mkMonom, p]
      have hp := congrArg (fun f => (f p).1) hEq
      simpa [Φ, hmk] using hp
    · rw [coeff_eq_zero_of_totalDegree_le G₁.2.1 hm,
        coeff_eq_zero_of_totalDegree_le G₂.2.1 hm]
  have : Finite S := Finite.of_injective Φ hΦ_inj
  exact Set.toFinite S

/-- Effective-to-qualitative Shafarevich plane-curve presentation finiteness for bounded genus
`2 ≤ C.genus ≤ g`: `SmallModel A` implies the existence of a finite set `𝒯` of irreducible
bivariate polynomials over `F` of total degree `≤ 8 * g - 8` such that every smooth proper
geometrically integral curve `C` over `F` with `2 ≤ C.genus ≤ g` and good reduction outside `S`
admits generating coordinates `z : Fin 2 → C.field` (`adjoin F (Set.range z) = ⊤`) annihilating
some `G ∈ 𝒯` (`aeval z G = 0`). -/
theorem qualitative_shafarevich_of_smallModel {A : ℕ → ℕ} (hSmall : SmallModel A)
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ) :
    ∃ 𝒯 : Set (MvPolynomial (Fin 2) F),
      𝒯.Finite ∧
      (∀ G ∈ 𝒯, Irreducible G ∧ G.totalDegree ≤ 8 * g - 8) ∧
      ∀ C : SmoothCurve F, 2 ≤ C.genus → C.genus ≤ g → C.IsGoodOutside S →
        ∃ G ∈ 𝒯, ∃ z : Fin 2 → C.field,
          IntermediateField.adjoin F (Set.range z) = ⊤ ∧ MvPolynomial.aeval z G = 0 := by
  let A_max : ℕ := ∑ j ∈ Finset.range (g + 1), A (j + finrank ℚ F)
  let B : ℝ := (A_max : ℝ) * conductorSize F S
  let 𝒯 : Set (MvPolynomial (Fin 2) F) :=
    {G | Irreducible G ∧ G.totalDegree ≤ 8 * g - 8 ∧
      ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B}
  have h𝒯_fin : 𝒯.Finite :=
    (finite_bivariate_of_totalDegree_and_height_le F (8 * g - 8) B).subset
      (fun G hG => ⟨hG.2.1, hG.2.2⟩)
  refine ⟨𝒯, h𝒯_fin, fun G hG => ⟨hG.1, hG.2.1⟩, ?_⟩
  intro C h2 hcg hgood
  have hmem_range : C.genus ∈ Finset.range (g + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hcg)
  have hA_le : A (C.genus + finrank ℚ F) ≤ A_max :=
    Finset.single_le_sum (f := fun j => A (j + finrank ℚ F))
      (fun _ _ => Nat.zero_le _) hmem_range
  have hB_le : (A (C.genus + finrank ℚ F) : ℝ) * conductorSize F S ≤ B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hA_le) (conductorSize_pos F S).le
  have hdeg_le : 8 * C.genus - 8 ≤ 8 * g - 8 := by omega
  obtain ⟨z, G, hadj, hirr, haeval, hdeg, hht⟩ :=
    HasPlaneModel.mono hdeg_le hB_le (hSmall F C S h2 hgood)
  exact ⟨G, ⟨hirr, hdeg, hht⟩, z, hadj, haeval⟩

/-- Fixed-genus specialization (`C.genus = g`, `2 ≤ g`) of `SmallModel A` with the direct single
height cutoff `A (g + finrank ℚ F) * conductorSize F S`. -/
theorem qualitative_shafarevich_fixed_genus_of_smallModel {A : ℕ → ℕ} (hSmall : SmallModel A)
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ℕ) (hg : 2 ≤ g) :
    ∃ 𝒯 : Set (MvPolynomial (Fin 2) F),
      𝒯.Finite ∧
      (∀ G ∈ 𝒯, Irreducible G ∧ G.totalDegree ≤ 8 * g - 8 ∧
        ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤
          A (g + finrank ℚ F) * conductorSize F S) ∧
      ∀ C : SmoothCurve F, C.genus = g → C.IsGoodOutside S →
        ∃ G ∈ 𝒯, ∃ z : Fin 2 → C.field,
          IntermediateField.adjoin F (Set.range z) = ⊤ ∧ MvPolynomial.aeval z G = 0 := by
  let B : ℝ := A (g + finrank ℚ F) * conductorSize F S
  let 𝒯 : Set (MvPolynomial (Fin 2) F) :=
    {G | Irreducible G ∧ G.totalDegree ≤ 8 * g - 8 ∧
      ∑ m ∈ G.support, absoluteLogHeight (G.coeff m) ≤ B}
  have h𝒯_fin : 𝒯.Finite :=
    (finite_bivariate_of_totalDegree_and_height_le F (8 * g - 8) B).subset
      (fun G hG => ⟨hG.2.1, hG.2.2⟩)
  refine ⟨𝒯, h𝒯_fin, fun _ hG => hG, ?_⟩
  intro C hgen hgood
  have h2 : 2 ≤ C.genus := by omega
  obtain ⟨z, G, hadj, hirr, haeval, hdeg, hht⟩ := hSmall F C S h2 hgood
  rw [hgen] at hdeg hht
  exact ⟨G, ⟨hirr, hdeg, hht⟩, z, hadj, haeval⟩

/-- Top-level deduction from `EffectiveShafarevich.Statement` to qualitative Shafarevich plane-curve
presentation finiteness (`adjoin F (Set.range z) = ⊤ ∧ aeval z G = 0` for some `G ∈ 𝒯`) for curves
of bounded genus `2 ≤ C.genus ≤ g` with good reduction outside `S`. -/
theorem qualitative_shafarevich_of_statement (hStmt : Statement)
    (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ) :
    ∃ 𝒯 : Set (MvPolynomial (Fin 2) F),
      𝒯.Finite ∧
      (∀ G ∈ 𝒯, Irreducible G ∧ G.totalDegree ≤ 8 * g - 8) ∧
      ∀ C : SmoothCurve F, 2 ≤ C.genus → C.genus ≤ g → C.IsGoodOutside S →
        ∃ G ∈ 𝒯, ∃ z : Fin 2 → C.field,
          IntermediateField.adjoin F (Set.range z) = ⊤ ∧ MvPolynomial.aeval z G = 0 :=
  qualitative_shafarevich_of_smallModel hStmt F S g

end NorthcottAndCurveFiniteness

end EffectiveShafarevich

end
