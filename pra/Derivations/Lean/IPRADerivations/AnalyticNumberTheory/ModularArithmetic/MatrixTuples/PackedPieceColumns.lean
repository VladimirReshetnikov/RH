import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAverage

/-! # Decomposing an invariant trace sum by residue code

For each fixed code, first average the matrix test over its translated
residues. The weight of this column is the trace at the original code.
This isolates the label average from the representation and its trace. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralProjection (traceWeights subst_traceWeights)
open RationalMatrixAlgebra
open RationalMatrixAverages (avg_agrees avg_weighted weighted subst_weighted weightedRows_at
  weightedRowsData subst_weightedRowsData columnAverages)
open RationalMatrixFamilies (agrees totalsData subst_totalsData)
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2}
  {p a m d y z W T i s u O : PTm n}

def pieceColumns (F V J : PTm 2) (p a m d y z W T O s u t x : PTm n) :=
  let N := size (pieceModulus p a) m m
  let C := totalsData (pieceLabelCount p a m z) t (pieceData p a m d y z W T zero t x)
  weighted traceReader (columnAverages (pieceArray F J)) N (traceWeights V O s N u) C t

ipra_subst pieceColumns [subst_weighted,subst_size,subst_pieceModulus,subst_traceWeights,
  subst_totalsData,subst_pieceLabelCount,subst_pieceData]

theorem pieceAverage_columns (F V J : PTm 2) (p a m d y z W T O s u t x : PTm n) :
    Γ ⊢[PRAAx] matEq (pieceAverage F V J p a m d y z W T O s u t x)
      (pieceColumns F V J p a m d y z W T O s u t x) t t := by
  unfold pieceAverage pieceColumns
  refine matEq_trans ?_ (avg_weighted traceReader (pieceArray F J) _ _ _ _ _)
  apply avg_agrees
  unfold agrees
  ipra_enter [_hr] using [subst_matEq,subst_inst2,subst_pairT,subst_pieceData,subst_weightedRowsData,
    subst_traceWeights,subst_size,subst_pieceModulus,subst_pieceLabelCount]
  refine matEq_trans (matEq_of_eq (translatedSum_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (matEq_of_eq (weightedRows_at _ _ _ _ _ _ _)))
  exact pieceArray_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem pieceSum_columns (J : PTm 2) (t x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i)
    (v : Γ ⊢[PRAAx] pieceActs V p a m z W T O s u) :
    Γ ⊢[PRAAx] matEq (pieceSum F V J p a m d y z W T (unit p m) O s u t x)
      (pieceColumns F V J p a m d y z W T O s u t x) t t :=
  matEq_trans (matEq_symm (pieceAverage_eq J t x hp hf h v))
    (pieceAverage_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms pieceAverage_columns
#print axioms pieceSum_columns

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
