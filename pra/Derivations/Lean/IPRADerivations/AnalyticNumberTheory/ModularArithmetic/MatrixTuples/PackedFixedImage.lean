import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitLinks

/-! # Equivariance forces the image to be fixed

A source identity code pairs with the target identity. On target
fixed columns the latter acts as the identity even without any
assumption about the action of the unit on the entire space. -/

set_option autoImplicit false
set_option maxHeartbeats 1980000
set_option maxRecDepth 29600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul matEq_trans matMul_congr_right)
open RationalMatrixFamilies (selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F t : PTm 2}
  {p a m h z b V d y E X s v W T j P Q : PTm n}

theorem linksFixed.atMatrix (l : Γ ⊢[PRAAx] linksFixed A p a m h z b V d y E P Q)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y X) :
    Γ ⊢[PRAAx] matEq (matMul P (matMul E X d d d) d d d)
      (matMul E (matMul Q X d d d) d d d) d d := by
  ipra_elim l at X with [f] using [linksFixed,subst_fixedAtIdentity,subst_matEq,subst_matMul]

theorem fixedAtIdentity.atUnit (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] fixedAtIdentity t A p a m h z b V d y X) :
    let I := unit (pw p (signatureDepth a m h)) m
    Γ ⊢[PRAAx] matEq (matMul (inst2 A I y) X d d d) X d d := by
  have hi := unit_lt m (pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a m h))
  exact selectedFixed.atIndex f hi (.eqRefl _)

theorem linksUnits.carries (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (l : Γ ⊢[PRAAx] linksUnits A p a m h z b V d y E)
    (f : Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y X) :
    Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y (matMul E X d d d) := by
  unfold fixedAtIdentity selectedFixed
  ipra_enter [hx,hit] with [hp,c,l,f] using [Fermat.subst_prime,subst_pieceClass,
    subst_linksUnits,subst_fixedAtIdentity,subst_signatureDepth,subst_keyCount,subst_keyArgs,
    subst_actionArgs,subst_inst2,subst_unit,subst_matEq,subst_matMul,subst_ap2]
  ipra_scope i _ _ shifting [a,m,h]
  ipra_rw [sourceTag_at,sourceTag_at] at hit
  have link := hit.eqTrans (pieceClass.sameUnitIndex h' hp c)
  have bx := pieceClass.sourceUnit hp c hx link
  have bi := pieceClass.targetUnit (h := h') hp c
    (unit_lt m' (pw_one_le (le_trans Common.one_le_two hp.andE₁) (signatureDepth a' m' h')))
    (pieceClass.sameUnitIndex h' hp c)
  have e := linksUnits.atPair l bx bi link
  exact matEq_trans (linksFixed.atMatrix e f) (matMul_congr_right _ _ _ _ (fixedAtIdentity.atUnit hp f))

#print axioms linksFixed.atMatrix
#print axioms fixedAtIdentity.atUnit
#print axioms linksUnits.carries

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
