import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLastBorder

/-! # Acting on the first block of the last row space

Multiply two points at the auxiliary rank in projector order. The
remaining blocks of the row space stay fixed. This step concerns
the matrices before any reduction at the chosen places. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open RationalBlockMatrices (blockDiagMat)
open RationalDoubleCoset (codeRows borderProduct border_product_at border_product_isometric
  subst_point)
open RationalMatrixAlgebra (identityMat matMul matEq subst_matEq)
open TerminalNullChoice.Stage (rowRank)

def firstBlock (T S : PTm 2) (X D B t s : PTm 1) :=
  let r := auxiliaryRank X
  let h := two*fullCount (num 18480) X
  borderProduct T S (r*h) ((nearRank X*(num 5*r))*h) D B t s

variable {Γ : List (Fm PTm 1)} {T S : PTm 2} {d X D B t s : PTm 1}

theorem first_block_at (T S : PTm 2) (X p D B t s : PTm 1) :
    let i := firstBlock T S X D B t s
    let r := auxiliaryRank X
    let h := two*fullCount (num 18480) X
    let m := r*h
    let b := (nearRank X*(num 5*r))*h
    let k := rowRank X (nearRank X)*h
    let A := RationalDoubleCoset.point T p D m t
    let Z := RationalDoubleCoset.point S p B m s
    Γ ⊢[PRAAx] matEq (RationalDoubleCoset.point codeRows p (fstT i) k (sndT i))
      (blockDiagMat (matMul A Z m m m) (identityMat b) m b) k k := by
  intro i r h m b k A Z
  have dim : Γ ⊢[PRAAx] k ≐ m+b := by
    unfold k m b r rowRank
    ipra_ring
  ipra_rw [dim] using [subst_matEq,subst_point]
  exact border_product_at T S p m b D B t s

theorem first_block_point (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (ht : Γ ⊢[PRAAx] movingPoint T d X (auxiliaryRank X) D t)
    (hs : Γ ⊢[PRAAx] movingPoint S d X (auxiliaryRank X) B s) :
    let i := firstBlock T S X D B t s
    Γ ⊢[PRAAx] movingPoint codeRows d X (rowRank X (nearRank X)) (fstT i) (sndT i) := by
  have alg := (trace_basis_at_level d X res).andE₂.andE₁.andE₁
  exact border_product_isometric (nearRank X*(num 5*auxiliaryRank X)) alg ht hs

#print axioms first_block_at
#print axioms first_block_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
