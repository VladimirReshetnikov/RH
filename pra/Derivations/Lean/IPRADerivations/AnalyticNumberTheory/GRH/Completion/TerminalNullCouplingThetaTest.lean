import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDegreeTest
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingDigitList

/-! A decidable test for the true list bounds and the exact total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (p r d U M L E J z : PTm n) :=
  couplingTotal p (chosenExponents M (digitRows r L E) L) (digitRows d L J) L + prefDegree d U z
ipra_subst cost [subst_couplingTotal,subst_chosenExponents,subst_digitRows,subst_prefDegree]

def valid (p r d U M L E J z : PTm n) :=
  lt E (pw r L) ⋏ lt J (pw d L) ⋏ (cost p r d U M L E J z ≐ d)
ipra_subst valid [subst_cost]

def test (p r d U M L E J z : PTm n) :=
  eqb (pairT (monus (succ E) (pw r L)) (pairT (monus (succ J) (pw d L)) (cost p r d U M L E J z)))
    (pairT zero (pairT zero d))
ipra_subst test [subst_cost]

private theorem unpack {x y v w : PTm n} (e : Γ ⊢[PRAAx] pairT x y ≐ pairT v w) :
    Γ ⊢[PRAAx] (x ≐ v) ⋏ (y ≐ w) :=
  .andI ((fst_pair x y).eqSymm.eqTrans ((congrFst e).eqTrans (fst_pair v w)))
    ((snd_pair x y).eqSymm.eqTrans ((congrSnd e).eqTrans (snd_pair v w)))

theorem valid_of_test (p r d U M L E J z : PTm n)
    (h : Γ ⊢[PRAAx] neg (test p r d U M L E J z ≐ zero)) :
    Γ ⊢[PRAAx] valid p r d U M L E J z := by
  have e := unpack (Valuation.eq_of_eqb_ne h)
  exact .andI e.andE₁ (unpack e.andE₂)

theorem test_of_valid (p r d U M L E J z : PTm n)
    (h : Γ ⊢[PRAAx] valid p r d U M L E J z) :
    Γ ⊢[PRAAx] neg (test p r d U M L E J z ≐ zero) := by
  have e : Γ ⊢[PRAAx] test p r d U M L E J z ≐ one :=
    eqb_of_eq (Common.congrPairT h.andE₁ (Common.congrPairT h.andE₂.andE₁ h.andE₂.andE₂))
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

#print axioms valid_of_test
#print axioms test_of_valid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
