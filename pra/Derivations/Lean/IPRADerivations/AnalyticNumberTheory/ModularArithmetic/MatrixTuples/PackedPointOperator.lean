import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceSum

/-! # A weighted operator restricted to a single residue

At a fixed deep level retain only codes belonging to the piece
whose coarse residue is X. The resulting operator sums the deep
actions with zero or one as coefficients, before taking the trace. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne subst_scalarZero)
open RationalMatrixAlgebra (condVal isEq subst_condVal subst_isEq)
open RationalMatrixAverages (weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointWeight (F : PTm 2) (p a m d y z W T X k : PTm n) :=
  condVal (pieceBit F p a m d y z W T k)
    (condVal (isEq (pieceResidue p a m z k) X) scalarOne scalarZero) scalarZero

ipra_subst pointWeight [subst_condVal,subst_isEq,subst_pieceBit,subst_pieceResidue,
  subst_scalarOne,subst_scalarZero]

def pointData (p a m d y z W T X : PTm n) :=
  pairT (pairT (pairT p a) (pairT m d)) (pairT (pairT (pairT y z) (pairT W T)) X)

ipra_subst pointData

def pointWeights (F : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let h := fstT (sndT (var 1))
  pointWeight F (fstT (fstT l)) (sndT (fstT l)) (fstT (sndT l)) (sndT (sndT l))
    (fstT (fstT h)) (sndT (fstT h)) (fstT (sndT h)) (sndT (sndT h)) (sndT (sndT (var 1))) (var 0)

theorem pointWeights_at (F : PTm 2) (p a m d y z W T X k : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointWeights F) k (pointData p a m d y z W T X) ≐
      pointWeight F p a m d y z W T X k := by
  ipra_eval! [pointWeights,pointData,subst_pointWeight]

def pointOperator (F V : PTm 2) (p a m d y z W T X s u : PTm n) :=
  weighted (pointWeights F) V (size (pieceModulus p a) m m) (pointData p a m d y z W T X) u s

ipra_subst pointOperator [subst_weighted,subst_size,subst_pieceModulus,subst_pointData]

#print axioms pointWeights_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
