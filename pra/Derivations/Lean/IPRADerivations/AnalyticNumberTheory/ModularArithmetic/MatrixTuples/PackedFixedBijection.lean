import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedImage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityProjections
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFixedPreimages

/-! # Recovering the inverse from a preimage of the source projection

The forward map E intertwines all paired units and is injective on
the target fixed space. For the inverse, take any target-fixed D
with ED equal to the source projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul subst_matMul matEq subst_matEq)
open RationalMatrixFamilies (injectiveOnFixed subst_injectiveOnFixed fixedPreimage selectedFixed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A : PTm 2}
  {p a m h z b V d y E D s v W T j X : PTm n}

def injectiveOnTarget (A : PTm 2) (p a m h z b V d y E : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let u := keyArgs p a m h z zero zero zero (actionArgs b V d y)
  injectiveOnFixed targetTag A (keyCount p a m h) d u y (inst2 targetTag (unit q m) u) E

def liftsProjection (A : PTm 2) (p a m h z b V d y E D : PTm n) :=
  fixedAtIdentity targetTag A p a m h z b V d y D ⋏
  matEq (matMul E D d d d) (identityProjection sourceTag A p a m h z b V d y) d d

ipra_subst injectiveOnTarget [subst_injectiveOnFixed,subst_keyCount,subst_inst2,subst_unit,
  subst_keyArgs,subst_actionArgs,subst_signatureDepth,subst_ap2]
ipra_subst liftsProjection [subst_fixedAtIdentity,subst_matEq,subst_matMul,subst_identityProjection]

theorem fixedAtIdentity.project (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] fixedAtIdentity sourceTag A p a m h z b V d y X) :
    Γ ⊢[PRAAx] matEq (matMul (identityProjection sourceTag A p a m h z b V d y) X d d d) X d d :=
  selectedFixed.average (identityOrder_pos sourceTag a m h z (actionArgs b V d y) hp) f

theorem liftsProjection.backward (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] liftsProjection A p a m h z b V d y E D) :
    Γ ⊢[PRAAx] mapsFixed sourceTag targetTag A p a m h z b V d y D E := by
  unfold mapsFixed
  ipra_enter [f] with [hp,s] using [Fermat.subst_prime,subst_liftsProjection,subst_fixedAtIdentity,
    subst_matEq,subst_matMul]
  exact fixedPreimage.compose s (fixedAtIdentity.project hp f)

theorem liftsProjection.forward (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (l : Γ ⊢[PRAAx] linksUnits A p a m h z b V d y E)
    (i : Γ ⊢[PRAAx] injectiveOnTarget A p a m h z b V d y E)
    (u : Γ ⊢[PRAAx] liftsProjection A p a m h z b V d y E D) :
    Γ ⊢[PRAAx] mapsFixed targetTag sourceTag A p a m h z b V d y E D := by
  unfold mapsFixed
  ipra_enter [f] with [hp,c,l,i,u] using [Fermat.subst_prime,subst_pieceClass,subst_linksUnits,
    subst_injectiveOnTarget,subst_liftsProjection,subst_fixedAtIdentity,subst_matEq,subst_matMul]
  have g := linksUnits.carries hp c l f
  exact .andI g (fixedPreimage.unique i u f (fixedAtIdentity.project hp g))

#print axioms fixedAtIdentity.project
#print axioms liftsProjection.backward
#print axioms liftsProjection.forward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
