import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoiceData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedBits
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrderBits

/-! # Four bounded tests for ordering marked frames -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

variable {D : Data n} {X Y : Lift n} {U V : OrbitMap n}
variable {W M R T p b s t h m k : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)

structure Ballot (n : ℕ) where
  leftClass : BFm n
  rightClass : BFm n
  leftTerm : BFm n
  rightTerm : BFm n

def ballot (D : Data n) (X Y : Lift n) (U V : OrbitMap n) (W M R T p b s h : PTm n) : Ballot n :=
  let q := p+(b+p)
  let A := matSub Y.step X.step q q
  let B := matNeg A q q
  let G := formAt D X
  let H := formAt D Y
  ⟨U.classTest V G H X.middle Y.middle D.mark M p b h D.width X.matrix Y.matrix A,
    V.classTest U H G Y.middle X.middle D.mark M p b h D.width Y.matrix X.matrix B,
    U.termTest V W G M R T s D.top D.mark D.width p b X.matrix Y.matrix A
      D.action X.action Y.action h X.index Y.index,
    V.termTest U W G M R T s D.top D.mark D.width p b Y.matrix X.matrix B
      D.action Y.action X.action h Y.index X.index⟩

def Ballot.ranked (L : Ballot n) (a c m k : PTm n) :=
  (formula L.leftClass ⟶ le a c) ⋏ (formula L.rightClass ⟶ le c a) ⋏
  (formula L.leftTerm ⟶ le m k) ⋏ (formula L.rightTerm ⟶ le k m)

private theorem curry_four {A B C D E : Fm PTm n}
    (z : Γ ⊢[PRAAx] (A ⋏ B ⋏ C ⋏ D ⟶ E)) :
    Γ ⊢[PRAAx] (A ⟶ B ⟶ C ⟶ D ⟶ E) := by
  ipra_enter [a,b,c,d] with [z]
  exact z.impE (.andI a (.andI b (.andI c d)))

theorem order_of_ranked
    (z : Γ ⊢[PRAAx] (ballot D X Y U V W M R T p b s h).ranked X.index Y.index m k) :
    Γ ⊢[PRAAx] order D X Y U V W M R T p b s h m k :=
  .andI z.andE₁ (.andI z.andE₂.andE₁ (.andI
    (curry_four z.andE₂.andE₂.andE₁) (curry_four z.andE₂.andE₂.andE₂)))

#print axioms order_of_ranked

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
