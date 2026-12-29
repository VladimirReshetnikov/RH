import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityActions
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityBalance

/-! # A matrix criterion for equality of the two translated masses

One map intertwines both the test and the two representatives.
Its products with a reverse map give the two sums of retained
actions. Neither a bijection on the identity fibres nor a division
by their orders is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAverages (actionTraceWeights)
open RationalMatrixAlgebra (matMul matEq subst_matMul subst_matEq)
open RationalMatrixFamilies (kept)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p a m h z c F d y X Y E D : PTm n}

def actionSum (t A : PTm 2) (p a m h z c F d y : PTm n) :=
  matSum (kept t A) (keyCount p a m h) (identityActionArgs t p a m h z c F d y) d

ipra_subst actionSum [subst_matSum,subst_keyCount,subst_identityActionArgs]

def transfersAction (A : PTm 2) (p a m h z c F d y X Y E D : PTm n) :=
  matEq (matMul F E d d d) (matMul E F d d d) d d ⋏
  matEq (matMul (inst2 A X y) E d d d) (matMul E (inst2 A Y y) d d d) d d ⋏
  matEq (matMul E D d d d) (actionSum sourceTag A p a m h z c F d y) d d ⋏
  matEq (matMul D E d d d) (actionSum targetTag A p a m h z c F d y) d d

ipra_subst transfersAction [subst_matEq,subst_matMul,subst_inst2,subst_actionSum]

theorem transfersAction.identityMass_eq
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (hy : Γ ⊢[PRAAx] lt Y (keyCount p a m h))
    (tr : Γ ⊢[PRAAx] transfersAction A p a m h z c F d y X Y E D) :
    Γ ⊢[PRAAx] identityMass sourceTag (traceTable A) p a m h z (actionArgs c F d y) X ≐
      identityMass targetTag (traceTable A) p a m h z (actionArgs c F d y) Y := by
  ipra_obtain ⟨ambient,op,ab,ba⟩ := tr
  let q := pw p (signatureDepth a m h)
  exact actionTraceWeights.sum_intertwine
    (traceTable.identity sourceTag z c F (frameInverse q m m X) act hx)
    (traceTable.identity targetTag z c F (frameInverse q m m Y) act hy) ambient op ab ba

#print axioms transfersAction.identityMass_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
