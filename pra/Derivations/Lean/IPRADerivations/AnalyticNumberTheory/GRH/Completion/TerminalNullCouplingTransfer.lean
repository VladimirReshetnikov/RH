import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! Transfer the output allowance from the rational table to the actual sparse polynomial coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode)
open TerminalFillingKronecker (labelRange)
open TerminalJetExponential (scales)
open ReplayLinear (needed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_coefficient_integral (a : FamilyNetwork n) (H b D I C d A J L R c B l j : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le (scaleLoss a.p D d L) (succ H))
    (hI : Γ ⊢[PRAAx] le I D) (sc : Γ ⊢[PRAAx] scales a.p D I C)
    (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p (needed a b D I d j)))
      (scaledCoefficient a H b D d A J L R c B l j)) := by
  have eq := network_agreement a H b D d A J L R c B l j zero hp hl hW ha hc
    (le_congr (zero_add _).eqSymm (.eqRefl _) high)
  exact RationalPrimeDivisibility.integral_of_agreement hp (VectorJet.nat_integral _ _ hp) eq
    (catalogue_integral a H b D I C d j _ A J L R c _ hp hI sc hb perm lim ha hc)

#print axioms scaled_coefficient_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
