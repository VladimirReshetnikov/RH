import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferentInverse
import IPRADerivations.DiophantineNumberTheory.QuadraticPowerSaturation

/-! # The different on the nilpotent branch of a quadratic generator

Put P = k+1 and let J be multiplication by X Φ′ modulo Φ = Φ_P.
Modulo K = H D the power collision selects the idempotent e on which β
is nilpotent. Apply J there and the identity on the complementary part.
The cofactor recovers P times the original entry from this mixed column. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.Algebra
open HermitianForms (norm)
open QuadraticPrincipalIdeal
  (entry scale mixRe mixIm principalBit test quotient fraction_quotient pairDot_test test_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.QuadraticGenerator (powerBit selectedArgs power_split eventual saturation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitReal (f g : ZB) := mixRe f g (applyDifferent f) (applyDifferent g)
def splitImag (f g : ZB) := mixIm f g (applyDifferent f) (applyDifferent g)
def splitArgs (k T K x : PTm n) :=
  selectedArgs T K (rank k) x (differentMatrix k)

def splitBit (f g : ZB) (k T K x : PTm n) (η : QT n) :=
  principalBit (splitReal f g) (splitImag f g) (-ZT.ofNat T) (ZT.ofNat one) η K (rank k)
    (splitArgs k T K x)

def differentBit (f g : ZB) (k T K x : PTm n) (η : QT n) :=
  principalBit (applyDifferent f) (applyDifferent g) (-ZT.ofNat T) (ZT.ofNat one) η K
    (rank k) (differentArgs k x)

theorem split_iff (f g : ZB) (k T K x : PTm n) (η : QT n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T K x η))
      (le one (powerBit f g T K (rank k) x η) ⋏ le one (differentBit f g k T K x η)) :=
  power_split GaussianSignedAction.row f g T K (rank k) x (differentMatrix k) η hk

/-- Equivalently, JX passes and some common power of β sends X into the test kernel. -/
theorem split_eventual (f g : ZB) (k T K x : PTm n) (η : QT n)
    (hk : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] Fm.iff (le one (splitBit f g k T K x η))
      (eventual f g T K (rank k) x η ⋏ le one (differentBit f g k T K x η)) :=
  (split_iff f g k T K x η hk).iffTrans (.iffAnd (saturation f g T K _ x η hk) (.iffRefl _))

theorem split_test (f g : ZB) (k T K x i : PTm n) (η : QT n)
    (hk : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i (rank k))
    (h : Γ ⊢[PRAAx] le one (splitBit f g k T K x η)) :
    Γ ⊢[PRAAx] test (-ZT.ofNat T) (ZT.ofNat one) η
      (scale (ZT.ofNat (succ k)) (entry f g i x)) K :=
  (test_congr _ _ η _ _ K hk (recover_pair f g k x i hi)).iffMp
    (pairDot_test _ _ GaussianSignedAction.row _ _ η K (rank k) (differentArgs k x)
      (cofactorArgs k i) hk ((split_iff f g k T K x η hk).iffMp h).andE₂)

def recovery (f g : ZB) (k T H D x i : PTm n) (η : QT n) :=
  let a := -ZT.ofNat T
  let b := ZT.ofNat one
  let z := scale (ZT.ofNat (succ k)) (entry f g i x)
  let w := quotient a b η z (H*D)
  le one (splitBit f g k T (H*D) x η) ⟶ QT.eqFm z (scale (ZT.ofNat H) (QT.mul a b η w))

theorem split_recovery (f g : ZB) (k T H D x i : PTm n) (η : QT n)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] ZT.eq (norm (-ZT.ofNat T) (ZT.ofNat one) η) (ZT.ofNat D))
    (hi : Γ ⊢[PRAAx] lt i (rank k)) :
    Γ ⊢[PRAAx] recovery f g k T H D x i η :=
  .impI (fraction_quotient _ _ _ _ _ _ hd.wk hh.wk hn.wk
    (split_test f g k T _ x i η (Common.one_le_mul _ _ hh.wk hd.wk) hi.wk Prf.hyp0))

#print axioms split_iff
#print axioms split_eventual
#print axioms split_test
#print axioms split_recovery

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
