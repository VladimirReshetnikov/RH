import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageWeightedRows

/-! # Testing one translated residue at a time

Use the label as the row index and the scaled code as the column
index. Each row gives precisely the family tested in the corresponding
translated sum. Each column runs through all labels at one code. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (rowBody row_entry columnBody column_entry)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_agrees)
open RationalMatrixFamilies (agrees)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pieceArray (F J : PTm 2) : PTm 3 :=
  let l := fstT (var 2)
  let h := fstT (sndT (var 2))
  let r := sndT (sndT (var 2))
  let p := fstT (fstT l)
  let a := sndT (fstT l)
  let m := fstT (sndT l)
  let z := sndT (fstT h)
  pieceTerm F J p a m (sndT (sndT l)) (fstT (fstT h)) z (fstT (sndT h)) (sndT (sndT h))
    (pieceShift p a m z (var 0)) (fstT (sndT r)) (sndT (sndT r)) (var 1)

theorem pieceArray_at (F J : PTm 2) (p a m d y z W T t x R j : PTm n) :
    Γ ⊢[PRAAx] inst3 (pieceArray F J) R j (pieceData p a m d y z W T zero t x) ≐
      pieceTerm F J p a m d y z W T (pieceShift p a m z R) t x j := by
  ipra_eval! [pieceArray,pieceData,subst_pieceTerm,subst_pieceShift]

theorem pieceArray_column (F J : PTm 2) (p a m d y z W T t x R j : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody (pieceArray F J)) R
      (pairT j (pieceData p a m d y z W T zero t x)) ≐
      pieceTerm F J p a m d y z W T (pieceShift p a m z R) t x j :=
  (column_entry _ _ _ _).eqTrans (pieceArray_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem pieceArray_row (F J c : PTm 2) (p a m d y z W T t x R N w : PTm n) :
    Γ ⊢[PRAAx] matEq
      (weighted c (pieceBody F J) N w (pieceData p a m d y z W T (pieceShift p a m z R) t x) t)
      (weighted c (rowBody (pieceArray F J)) N w (pairT R (pieceData p a m d y z W T zero t x)) t) t t := by
  apply weighted_agrees
  unfold agrees
  ipra_enter [_hj] using [subst_matEq,subst_inst2,subst_pairT,subst_pieceData,subst_pieceShift]
  ipra_rw [fst_pair _ _,snd_pair _ _] using [subst_matEq,subst_inst3]
  exact matEq_of_eq ((pieceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    (pieceArray_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms pieceArray_at
#print axioms pieceArray_column
#print axioms pieceArray_row

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
