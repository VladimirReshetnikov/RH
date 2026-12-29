import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalContributions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearMatrixSum

/-! # Shear-weighted radical sums in the common test space

Even at a prime dividing the denominator, each weighted translate
factors through the corresponding unweighted translate. The finite
row test consequently uses no polynomial or precision parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open PackedRectangle (horner scalarMatrix shearMatrixSum shearMatrixSum_eq_of_counts subst_shearMatrixSum
  homCount constantShearCounts constantShearCounts_of_horner)
open RationalInnerInverse (inRows inRows_trans rows_of_factor)
open RationalMatrixAlgebra (matEq matEq_trans matMul matMul_congr_left matMul_assoc subst_matMul)
open RationalMatrixScaling (scalarMat scaleMat_eq_mul_left)
open RationalSignedInteger (natCode)
open RationalSignedPairing (moved)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d b P W T D h y k g : PTm n} {F : PTm 2}

def shearTranslate (q d b g P W T h : PTm n) :=
  let m := Tuple.total q d one
  let a := pairT m (Tuple.args q d one)
  let x := pairT (radicalData q d b) a
  let R := shearMatrixSum (moved radicalTupleAt tupleAction) q P b (monus d b) W T h x m
  matMul R (inst2 tupleAction g a) m m m

ipra_subst shearTranslate [subst_matMul,subst_shearMatrixSum,subst_inst2,subst_radicalData,
  Tuple.subst_total,Tuple.subst_args,subst_pairT]

theorem shearTranslate_factor_of_counts (q g : PTm n)
    (hc : Γ ⊢[PRAAx] constantShearCounts q P b (monus d b) W T h) :
    let m := Tuple.total q d one
    let H := scalarMat (natCode (homCount P b (monus d b) W T)) m
    Γ ⊢[PRAAx] matEq (shearTranslate q d b g P W T h)
      (matMul H (radicalTranslate q d b g) m m m) m m := by
  intro m H
  let a := pairT m (Tuple.args q d one)
  let u := inst2 tupleAction g a
  have r := shearMatrixSum_eq_of_counts (moved radicalTupleAt tupleAction) q
    (pairT (radicalData q d b) a) m hc
  have z := matEq_trans r (scaleMat_eq_mul_left _ _ _ _)
  exact matEq_trans (matMul_congr_left u m m m z) (matMul_assoc H (radicalMatrixSum q d b) u m m m m)

theorem shearTranslate_rows_of_counts
    (hc : Γ ⊢[PRAAx] constantShearCounts q P b (monus d b) W T h)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d) (hg : Γ ⊢[PRAAx] lt g (Tuple.total q d one)) :
    let m := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shearTranslate q d b g P W T h) m m m :=
  inRows_trans (radicalTranslate_rows hl hb hg)
    (rows_of_factor (shearTranslate_factor_of_counts q g hc))

theorem shearTranslate_factor (q g : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (PackedRectangle.size P (monus d b) (monus d b)))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] PackedRectangle.mul P (monus d b) (monus d b) (monus d b) D
      (horner F P (monus d b) T y k) ≐ scalarMatrix P (monus d b) h) :
    let m := Tuple.total q d one
    let H := scalarMat (natCode (homCount P b (monus d b) W T)) m
    Γ ⊢[PRAAx] matEq (shearTranslate q d b g P W T h)
      (matMul H (radicalTranslate q d b g) m m m) m m :=
  shearTranslate_factor_of_counts q g (constantShearCounts_of_horner q hp ht hw hs)

theorem shearTranslate_rows (hp : Γ ⊢[PRAAx] le two P)
    (ht : Γ ⊢[PRAAx] lt T (PackedRectangle.size P (monus d b) (monus d b)))
    (hw : Γ ⊢[PRAAx] horner F P b W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] PackedRectangle.mul P (monus d b) (monus d b) (monus d b) D
      (horner F P (monus d b) T y k) ≐ scalarMatrix P (monus d b) h)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d) (hg : Γ ⊢[PRAAx] lt g (Tuple.total q d one)) :
    let m := Tuple.total q d one
    Γ ⊢[PRAAx] inRows (radicalGram q d) (shearTranslate q d b g P W T h) m m m :=
  shearTranslate_rows_of_counts (constantShearCounts_of_horner q hp ht hw hs) hl hb hg

#print axioms shearTranslate_factor_of_counts
#print axioms shearTranslate_rows_of_counts
#print axioms shearTranslate_factor
#print axioms shearTranslate_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
