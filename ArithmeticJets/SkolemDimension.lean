-- ArithmeticJets/SkolemDimension.lean
module

public import ArithmeticJets.SkolemWave

/-! # Independence and primary decomposition inside invariant spaces -/

@[expose] public section
noncomputable section
namespace ArithmeticJets.Skolem

open Finset Module

/-- Distinct generalized components separate after passing to the quotient by `V`. -/
theorem separate {s : ℕ} (V : Submodule ℂ SeqC) (hV : ∀ x ∈ V, shift x ∈ V)
    (β : Fin s → ℂ) (hb : Function.Injective β) (w : Fin s → SeqC)
    (hw : ∀ i, w i ∈ shift.maxGenEigenspace (β i)) (hsum : ∑ i, w i ∈ V) :
    ∀ i, w i ∈ V := by
  let T : Module.End ℂ (SeqC ⧸ V) := V.mapQ V shift (fun x hx ↦ hV x hx)
  have hc : T.comp V.mkQ = V.mkQ.comp shift := rfl
  have hw' (i : Fin s) : V.mkQ (w i) ∈ T.maxGenEigenspace (β i) :=
    Module.End.mapsTo_genEigenspace_of_comp V.mkQ hc (β i) ⊤ (hw i)
  have hzero : ∑ j, V.mkQ (w j) = 0 := by
    rw [← map_sum, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hsum
  intro i
  rw [← Submodule.ker_mkQ V, LinearMap.mem_ker]
  have hdis : Disjoint (T.maxGenEigenspace (β i))
      (⨆ j : Fin s, ⨆ _ : j ≠ i, T.maxGenEigenspace (β j)) :=
    (T.independent_maxGenEigenspace.comp hb) i
  apply Submodule.disjoint_def.mp hdis _ (hw' i)
  rw [← neg_neg (V.mkQ (w i))]
  apply Submodule.neg_mem
  have hrest : ∑ j ∈ univ.erase i, V.mkQ (w j) = - V.mkQ (w i) :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ _ (mem_univ i)).trans hzero)
  rw [← hrest]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (mem_erase.mp hj).1 (hw' j))

end ArithmeticJets.Skolem

namespace ArithmeticJets.Skolem
open Polynomial Module Finset

/-- A nonzero wave inside an invariant space consumes at least its full degree plus one
in the corresponding primary component. -/
theorem wave_cost (V : Submodule ℂ SeqC) [FiniteDimensional ℂ V]
    (hV : ∀ x ∈ V, shift x ∈ V) {b : ℂ} (hb : b ≠ 0) {P : ℂ[X]} (hp : P ≠ 0)
    (hw : wave b P ∈ V) :
    P.natDegree + 1 ≤ finrank ℂ (End.maxGenEigenspace (shift.restrict hV) b) := by
  let T : End ℂ V := shift.restrict hV
  let U := T.maxGenEigenspace b
  let x : V := ⟨wave b P, hw⟩
  have hx : x ∈ U := by
    change x ∈ End.genEigenspace (shift.restrict hV) b ⊤
    rw [End.genEigenspace_restrict]
    exact (shift.mem_maxGenEigenspace b _).mpr ⟨_, (wave_order hb hp).1⟩
  have hU : ∀ y ∈ U, T y ∈ U :=
    fun _ hy ↦ End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) b hy
  let y : U := ⟨x, hx⟩
  have hy : y ∈ End.maxGenEigenspace (T.restrict hU) b := by
    change y ∈ End.genEigenspace (T.restrict hU) b ⊤
    rw [End.genEigenspace_restrict]
    exact hx
  by_contra! h
  have hle : finrank ℂ U ≤ P.natDegree := Nat.le_of_lt_succ h
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank] at hy
  have hz : y ∈ End.genEigenspace (T.restrict hU) b P.natDegree :=
    by rw [End.genEigenspace_eq_genEigenspace_finrank_of_le _ _ hle]; exact hy
  rw [End.genEigenspace_restrict, Submodule.mem_comap] at hz
  change x ∈ End.genEigenspace (shift.restrict hV) b P.natDegree at hz
  rw [End.genEigenspace_restrict, Submodule.mem_comap, End.mem_genEigenspace_nat] at hz
  exact (wave_order hb hp).2 hz

/-- The different frequencies charge disjoint subspaces. -/
theorem total_cost (V : Submodule ℂ SeqC) [FiniteDimensional ℂ V]
    (hV : ∀ x ∈ V, shift x ∈ V) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (hinj : Function.Injective β) (hb : ∀ i, β i ≠ 0) (hp : ∀ i, Q i ≠ 0)
    (hw : ∀ i, wave (β i) (Q i) ∈ V) :
    ∑ i, ((Q i).natDegree + 1) ≤ finrank ℂ V := by
  let T : End ℂ V := shift.restrict hV
  let U := T.maxGenEigenspace ∘ β
  have hind : iSupIndep U := T.independent_maxGenEigenspace.comp hinj
  calc
    _ ≤ ∑ i, finrank ℂ (U i) :=
      sum_le_sum fun i _ ↦ wave_cost V hV (hb i) (hp i) (hw i)
    _ = finrank ℂ (DirectSum (Fin s) fun i ↦ ↥(U i)) :=
      (finrank_directSum ℂ fun i ↦ ↥(U i)).symm
    _ ≤ _ := LinearMap.finrank_le_finrank_of_injective hind.dfinsupp_lsum_injective

/-- Split the sequence into nonzero primary components, allowing empty support. -/
theorem decompose (V : Submodule ℂ SeqC) [FiniteDimensional ℂ V]
    (hV : ∀ x ∈ V, shift x ∈ V) (hinj : ∀ x ∈ V, shift x = 0 → x = 0)
    (x : V) :
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β ∧
      (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧ (x : SeqC) = ∑ i, wave (β i) (Q i) := by
  classical
  let T : End ℂ V := shift.restrict hV
  have hx : x ∈ ⨆ b : ℂ, T.maxGenEigenspace b := by
    rw [T.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  have hn (i : ↥f.support) : (f i.val : SeqC) ≠ 0 := by
    intro hz
    exact (Finsupp.mem_support_iff.mp i.property) (Subtype.ext hz)
  have hc (i : ↥f.support) : (f i.val : SeqC) ∈ shift.maxGenEigenspace i.val := by
    have hm : f i.val ∈ End.genEigenspace (shift.restrict hV) i.val ⊤ := hf i.val
    rw [End.genEigenspace_restrict] at hm
    exact hm
  have hb (i : ↥f.support) : i.val ≠ 0 := by
    intro hi
    obtain ⟨d, hd⟩ := (shift.mem_maxGenEigenspace _ _).mp (hc i)
    rw [show i.val • (1 : End ℂ SeqC) = 0 by rw [hi, zero_smul], sub_zero] at hd
    have stable (n : ℕ) : (shift ^ n) (f i.val) ∈ V := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hV _ ih
    apply hn i
    clear hi
    induction d with
    | zero => simpa using hd
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp] at hd
      exact ih (hinj _ (stable d) hd)
  have parts (i : ↥f.support) : ∃ P : ℂ[X], (f i.val : SeqC) = wave i.val P :=
    let ⟨_, hd⟩ := (shift.mem_maxGenEigenspace _ _).mp (hc i)
    exists_wave (hb i) hd
  choose Q hQ using parts
  let e := f.support.equivFin.symm
  refine ⟨f.support.card, fun i ↦ (e i).val, Q ∘ e,
    Subtype.coe_injective.comp e.injective, fun i ↦ hb (e i), ?_, ?_⟩
  · intro i h
    have hq := hQ (e i)
    change Q (e i) = 0 at h
    rw [h] at hq
    exact hn (e i) (by rw [hq]; ext; simp [wave])
  · change (x : SeqC) = ∑ i, wave (e i).val (Q (e i))
    simp_rw [← hQ]
    rw [Equiv.sum_comp e (fun j ↦ (f j.val : SeqC))]
    change (x : SeqC) = ∑ j ∈ f.support.attach, V.subtype (f j.val)
    rw [Finset.sum_attach f.support (fun j ↦ V.subtype (f j)), ← map_sum]
    exact congrArg V.subtype he.symm

end ArithmeticJets.Skolem
