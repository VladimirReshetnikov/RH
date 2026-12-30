import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleActionEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumProductEntry

/-! # Summing a test column over two-sided radical translates

At a fixed row x, each radical parameter U reads the coefficient
at g⁻¹ u(U)⁻¹ x. Retain multiplicities by summing over U directly. -/

set_option autoImplicit false
set_option maxHeartbeats 1730000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalFiniteSum (sum subst_sum)
open RationalGreedySubspaceSelection (matSum_mul_cell_eq_sum_of_rationalEq)
open RationalMatrixAlgebra (matMul subst_matMul matEq_at matMul_assoc)
open RationalSignedPairing (moved_at)
open RationalTranslatedRank (tupleAction tuple_actions_mul_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d b g x : PTm n}

def translateData (q d b g x W : PTm n) :=
  pairT (radicalData q d b) (pairT g (pairT x W))

def translateWeight : PTm 2 :=
  let a := fstT (var 1)
  let q := fstT a
  let d := fstT (sndT a)
  let b := sndT (sndT a)
  let u := radicalTuple q d b (var 0)
  let z := sndT (var 1)
  let y := Tuple.move true q d one u (fstT (sndT z))
  cell (sndT (sndT z)) (Tuple.move true q d one (fstT z) y) zero

def translateSum (q d b g x W : PTm n) :=
  sum translateWeight (pw (pw q b) (monus d b)) (translateData q d b g x W)

ipra_subst translateData [subst_radicalData,subst_pairT]
ipra_subst translateSum [subst_sum,subst_translateData,subst_ap2,PTm.subst_monus]

theorem translateWeight_at (q d b g x W U : PTm n) :
    Γ ⊢[PRAAx] inst2 translateWeight U (translateData q d b g x W) ≐
      cell W (Tuple.move true q d one g
        (Tuple.move true q d one (radicalTuple q d b U) x)) zero := by
  ipra_eval! [translateWeight,translateData,radicalData,subst_cell,Tuple.subst_move,subst_radicalTuple]

theorem translateSum_at (W : PTm n) (hf : Γ ⊢[PRAAx] field q d) (hb : Γ ⊢[PRAAx] le b d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q d one)) (hx : Γ ⊢[PRAAx] lt x (Tuple.total q d one)) :
    let M := Tuple.total q d one
    Γ ⊢[PRAAx] rationalEq (cell (matMul (radicalTranslate q d b g) W M M one) x zero)
      (translateSum q d b g x W) := by
  intro M
  unfold radicalTranslate
  refine rationalEq_trans (matEq_at (matMul_assoc _ _ _ _ _ _ _) hx (le_refl one)) (rationalEq_of_eq ?_)
  unfold radicalMatrixSum translateSum
  apply matSum_mul_cell_eq_sum_of_rationalEq _ _ hx (le_refl one)
  ipra_enter [hu] with [hf,hb,hg,hx] using [subst_field,Tuple.subst_total,Tuple.subst_args,
    subst_translateData,subst_inst2,subst_pairT,subst_radicalData,subst_rationalEq,subst_cell,subst_matMul]
  ipra_scope U _ _ shifting [W]
  ipra_rw [translateWeight_at,moved_at,radicalTuple_at] using [subst_rationalEq,subst_cell,
    subst_matMul,subst_inst2]
  exact rationalEq_symm (tuple_actions_mul_at W' hf.andE₁ (radical_tuple_lt U hf hb) hg hx (le_refl one))

#print axioms translateWeight_at
#print axioms translateSum_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
