import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueAverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFitKernel

/-! # Trace-weighted residue sums in the radical row space

The operator at the scaled precision may have arbitrary dimension.
For a nonempty piece, the action and commutation laws give row
inclusion in a single translate, hence in the common radical test.
The coarse residue of a retained code need not be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 1570000
set_option maxRecDepth 25100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open Primes (prime)
open RationalInnerInverse (inRows subst_inRows inRows_trans inRows_of_matEq eachInRows)
open RationalMatrixFamilies (subst_totalsData)
open RationalMatrixHorner (coefficientsIntegral)
open RationalPowerFit (weighted_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2}
  {p a m d y z W T i s u O : PTm n}

def residueSum (F V : PTm 2) (p a m d y z W T O s u : PTm n) :=
  pieceSum F V residueReader p a m d y z W T (unit p m) O s u (Tuple.total p m one) (pairT p m)

ipra_subst residueSum [subst_pieceSum,subst_unit,Tuple.subst_total,subst_pairT]

theorem residueColumns_rows (F V : PTm 2) (a d y z W T O s u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (residueTranslate p a m z)
      (pieceColumns F V residueReader p a m d y z W T O s u N (pairT p m)) N N N := by
  unfold pieceColumns
  apply weighted_rows
  unfold eachInRows
  ipra_enter [_hj] with [hp,hf] using [Fermat.subst_prime,subst_field,subst_inRows,subst_inst2,
    subst_residueTranslate,Tuple.subst_total,subst_totalsData,subst_pieceData,subst_pieceLabelCount,
    subst_size,subst_pieceModulus,subst_pairT]
  exact residue_column_rows F _ _ _ _ _ _ _ hp hf

theorem residueSum_translate (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m)
    (hc : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i)
    (v : Γ ⊢[PRAAx] pieceActs V p a m z W T O s u) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (residueTranslate p a m z) (residueSum F V p a m d y z W T O s u) N N N :=
  inRows_of_matEq (pieceSum_columns residueReader _ _ hp hc h v)
    (residueColumns_rows F V a d y z W T O s u hp hf)

theorem residueTranslate_rows (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (residueTranslate p a m z) N N N := by
  have w := pieceClass.width h
  have d := (basisTuple_read hf (pieceClass.frame hp h)).andE₂
  exact radicalTranslate_rows w.andE₁ w.andE₂ d.andE₁

theorem residueSum_rows (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m)
    (hc : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T i)
    (v : Γ ⊢[PRAAx] pieceActs V p a m z W T O s u) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (residueSum F V p a m d y z W T O s u) N N N :=
  inRows_trans (residueTranslate_rows hp hf h) (residueSum_translate hp hf hc h v)

#print axioms residueColumns_rows
#print axioms residueSum_translate
#print axioms residueTranslate_rows
#print axioms residueSum_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
