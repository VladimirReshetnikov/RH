import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalExcess

/-! The residual test at an ordinary nonsplit prime uses only the number of
lifts, the class count, and the logarithm reserve. Its denominator is p−1.
The test for an absorbed prime is integrality net of the correction. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)
open TerminalStandardTail (valid)
open Primes (prime)
open PolynomialBisection (zle_scale_cancel)
open RationalPrimeValuation (value)

variable {Γ : List (Fm PTm 1)}

def netIntegral (z : SourceData) (R : ZB) (A h p Q : PTm 1) :=
  zle (-(ZT.ofNat h*R.val p (var 0))) (ZT.ofNat (fact z.far*A)*value p Q)

def residualAt (z : SourceData) (R : ZB) (A h r c t p Q : PTm 1) :=
  residualBound A r z.lifts (fact z.far) h (z.near*z.base) c z.placeCount one t (monus p one)
    (value p Q) (R.val p (var 0))

def ordinaryResidue (m p : PTm 1) :=
  neg (rem (pred p) m ≐ zero) ⋏ neg (rem (succ p) m ≐ zero)

theorem ordinary_lifts (m p : PTm 1) (ordinary : Γ ⊢[PRAAx] ordinaryResidue m p) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ one := by
  dsimp only [liftMultiplier]
  ipra_rw [eqb_of_ne ordinary.andE₁,eqb_of_ne ordinary.andE₂,add_zero,Signum.sg_zero,monus_zero]
  ipra_ring

theorem paid_at (z : SourceData) (R : ZB) (A h r p Q : PTm 1)
    (paid : Γ ⊢[PRAAx] le (z.lifts*inst2 (principal z) p (var 0)*(z.baseLogDen*z.baseLogDen))
      (inst2 z.signed.neg p (var 0)))
    (integral : Γ ⊢[PRAAx] netIntegral z R A h p Q) :
    Γ ⊢[PRAAx] principalAt z R A h r p Q (var 0) := by
  simp only [principalAt,at_variable]
  exact principal_of_paid _ _ _ _ _ _ _ _ _ _ paid integral

theorem residual_at (z : SourceData) (R : ZB) (A h r c t p Q : PTm 1)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two z.modulus)
    (read : Γ ⊢[PRAAx] z.conductor ≐ c*z.modulus)
    (logs : Γ ⊢[PRAAx] le (t*z.baseLogDen) z.baseLogNum)
    (chosen : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (ordinary : Γ ⊢[PRAAx] ordinaryResidue z.lifts p)
    (cost : Γ ⊢[PRAAx] residualAt z R A h r c t p Q) :
    Γ ⊢[PRAAx] principalAt z R A h r p Q (var 0) := by
  have gain := principal_cap_at z p (var 0) c hp
  have loss := small_loss z p (var 0) (le_trans Common.one_le_two hp)
  simp only [at_variable] at gain loss
  have exactLoss := (loss chosen).eqTrans (congrMul (.eqRefl _) (ordinary_lifts _ _ ordinary))
  have credit := loss_credit _ _ _ _ _ _ _ _ _ hp exactLoss logs
  simp only [principalAt,at_variable]
  exact principal_of_residual _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Common.one_le_monus_of_lt one p hp) (gain hq read) credit cost

#print axioms ordinary_lifts
#print axioms paid_at
#print axioms residual_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
