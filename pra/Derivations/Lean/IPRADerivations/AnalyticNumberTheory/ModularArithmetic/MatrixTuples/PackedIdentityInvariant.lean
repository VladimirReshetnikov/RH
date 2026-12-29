import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionFixed
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityFixed

/-! # Each identity sum has fixed columns

On either side the opposite identity is a partner of every
member of the selected fibre. Thus each such member is a unit
and left multiplication by it preserves the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalMatrixFamilies (selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F : PTm 2}
  {p a m h d y z W T j s v : PTm n}

theorem pieceClass.sourceFixed (b V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y) :
    Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y
      (actionSum sourceTag A p a m h z b V d y) := by
  unfold fixedAtIdentity selectedFixed
  ipra_enter [hx,hit] with [hp,c,act] using [Fermat.subst_prime,subst_pieceClass,
    subst_multiplicativeAction,subst_signatureDepth,subst_keyCount,subst_keyArgs,subst_actionArgs,
    subst_inst2,subst_unit,subst_matEq,subst_matMul,subst_actionSum,subst_ap2]
  ipra_scope X _ _ shifting [a,m,h,b,V,d,y]
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a' m' h'))
  have e := hit
  ipra_rw [sourceTag_at,sourceTag_at] at e
  have link := e.eqTrans (pieceClass.sameUnitIndex h' hp c)
  have bx := pieceClass.sourceUnit hp c hx link
  have tr := pieceClass.sourceTranslation (actionArgs b' V' d' y') hp c
    bx (basisChange_unit m' hq) link
  exact carriesIndex.fixes hq bx act tr hit

theorem pieceClass.targetFixed (b V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y) :
    Γ ⊢[PRAAx] fixedAtIdentity targetTag A p a m h z b V d y
      (actionSum targetTag A p a m h z b V d y) := by
  unfold fixedAtIdentity selectedFixed
  ipra_enter [hx,hit] with [hp,c,act] using [Fermat.subst_prime,subst_pieceClass,
    subst_multiplicativeAction,subst_signatureDepth,subst_keyCount,subst_keyArgs,subst_actionArgs,
    subst_inst2,subst_unit,subst_matEq,subst_matMul,subst_actionSum,subst_ap2]
  ipra_scope X _ _ shifting [a,m,h,b,V,d,y]
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a' m' h'))
  have e := hit
  ipra_rw [targetTag_at,targetTag_at] at e
  have link := (pieceClass.sameUnitIndex h' hp c).eqTrans e.eqSymm
  have bx := pieceClass.targetUnit hp c hx link
  have tr := pieceClass.targetTranslation (actionArgs b' V' d' y') hp c
    (basisChange_unit m' hq) bx link
  exact carriesIndex.fixes hq bx act tr hit

#print axioms pieceClass.sourceFixed
#print axioms pieceClass.targetFixed

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
