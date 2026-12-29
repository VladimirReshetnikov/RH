import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceOccupancy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotRowSums

/-! # Row inclusion for arbitrary pieces of the finite partition

A failed occupancy test makes every summand zero, so operators need
satisfy the action and commutation laws only on occupied pieces. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 24300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open RationalInnerInverse (inRows subst_inRows inRows_of_matEq inRows_zero eachInRows)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalPowerFit (weighted_rows)
open RationalTensorPower (tensorSlot tensorSlot_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F V : PTm 2}
  {p a m d y z W T s u O f j : PTm n}

theorem residueSum_empty (V : PTm 2) (O s u B b : PTm n)
    (h : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ zero) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows B (residueSum F V p a m d y z W T O s u) b N N := by
  unfold residueSum pieceSum
  apply weighted_rows
  unfold eachInRows
  ipra_enter [hi] with [h] using [subst_pieceOccupied,subst_inRows,subst_inst2,subst_pieceData,
    subst_size,subst_pieceModulus,subst_unit,Tuple.subst_total,subst_pairT]
  have off := pieceOccupied_miss h hi
  refine inRows_of_matEq (matEq_of_eq ((pieceBody_at _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_))
    (inRows_zero _ _ _ _)
  exact condVal_zero off

theorem residueSum_rows_of_occupied (hf : Γ ⊢[PRAAx] field p m)
    (hc : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (v : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one ⟶ pieceActs V p a m z W T O s u) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] inRows (radicalGram p m) (residueSum F V p a m d y z W T O s u) N N N := by
  ipra_cases (pieceOccupied_cases F p a m d y z W T) as [off,on] with [hf,hc,v]
  · exact residueSum_empty V O s u _ _ off
  · exact residueSum_rows hf.andE₂.andE₂ hf hc (pieceOccupied_hit on) (v.impE on)

theorem residueSum_slot (B : PTm n) (hj : Γ ⊢[PRAAx] lt j f)
    (hf : Γ ⊢[PRAAx] field p m) (hc : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (v : Γ ⊢[PRAAx] pieceOccupied F p a m d y z W T ≐ one ⟶ pieceActs V p a m z W T O s u) :
    let M := Tuple.total p m one
    let N := pw M f*B
    Γ ⊢[PRAAx] inRows (tensorSlot (radicalGram p m) M f B j)
      (tensorSlot (residueSum F V p a m d y z W T O s u) M f B j) N N N :=
  tensorSlot_rows B hj (residueSum_rows_of_occupied hf hc v)

#print axioms residueSum_empty
#print axioms residueSum_rows_of_occupied
#print axioms residueSum_slot

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
