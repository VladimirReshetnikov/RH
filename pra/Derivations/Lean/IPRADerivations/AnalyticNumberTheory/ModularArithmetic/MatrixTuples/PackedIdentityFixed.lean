import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionBalance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFixed

/-! # The identity sum on a fixed image

When all actions selected by an identity test fix the columns of
a matrix, the sum multiplies it by the common fibre order. -/

set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 25400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (matEq matMul subst_matEq)
open RationalMatrixFamilies (selectedFixed subst_selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A t F : PTm 2}
  {p a m h z c V d y X s v W T j : PTm n}

def fixedAtIdentity (t A : PTm 2) (p a m h z c V d y X : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let u := keyArgs p a m h z zero zero zero (actionArgs c V d y)
  selectedFixed t A (keyCount p a m h) d u y (inst2 t (unit q m) u) X

ipra_subst fixedAtIdentity [subst_selectedFixed,subst_keyCount,subst_inst2,subst_unit,
  subst_keyArgs,subst_actionArgs,subst_signatureDepth,subst_ap2]

theorem fixedAtIdentity.sum (hX : Γ ⊢[PRAAx] fixedAtIdentity t A p a m h z c V d y X) :
    Γ ⊢[PRAAx] matEq (matMul (actionSum t A p a m h z c V d y) X d d d)
      (scaleMat (natCode (identityOrder t p a m h z (actionArgs c V d y))) X d d) d d :=
  selectedFixed.sum hX

theorem fixedAtIdentity.target (hp : Γ ⊢[PRAAx] prime p)
    (pc : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (hX : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z c V d y X) :
    Γ ⊢[PRAAx] matEq (matMul (actionSum targetTag A p a m h z c V d y) X d d d)
      (scaleMat (natCode (identityOrder sourceTag p a m h z (actionArgs c V d y))) X d d) d d := by
  let u := actionArgs c V d y
  have e := fixedAtIdentity.sum hX
  ipra_rw [pieceClass.identityOrder_eq h u u hp pc] at e using [subst_matEq,subst_scaleMat,subst_natCode]
  exact e

#print axioms fixedAtIdentity.sum
#print axioms fixedAtIdentity.target

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
