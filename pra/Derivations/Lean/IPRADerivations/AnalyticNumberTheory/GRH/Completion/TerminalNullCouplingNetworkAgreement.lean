import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingPrecisionMask

/-! Recover the filtered and scaled sparse coefficient from the full table, losing at most the uncancelled prime part of the common ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)
open TerminalFillingKronecker (totalDegree substitutedExponent)
open Valuation (val)
open TerminalJetExponential (divisor scales)
open ReplayLinear (needed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleLoss (p D d L : PTm n) :=
  monus (scaleCredit p D d L + val p (divisor p L)) (scaleDebit p D d L)
ipra_subst scaleLoss [subst_scaleCredit,subst_scaleDebit,FactorVector.subst_val,TerminalJetExponential.subst_divisor]

def scaledCoefficient (a : FamilyNetwork n) (H b D d A J L R c B l j : PTm n) :=
  let P := networkPolynomial a H b d A J L R B
  onTarget d (networkDegree a b A J L R) j j (multiply (unitScale a.p D d L c)
    (natCode (entry (coeff (pw a.p (succ H)) a.degree P j) l)))

theorem network_agreement (a : FamilyNetwork n) (H b D d A J L R c B l j k : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hl : Γ ⊢[PRAAx] lt l a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (hc : Γ ⊢[PRAAx] integral a.p c)
    (high : Γ ⊢[PRAAx] le (k + scaleLoss a.p D d L) (succ H)) :
    Γ ⊢[PRAAx] agreesAt a.p k (scaledCoefficient a H b D d A J L R c B l j)
      (wordSum a H b D d j (coordinateTable a H b d A J L R c B l) (tableLength a b d J L)) := by
  have exactSum := network_table a H b D d A J L R c B l j hp (le_trans (Common.one_le_succ _) hl) hW ha
  have red := network_reduction a H b d A J L R c B l j hp hl hW ha
  exact agree_congr (.eqRefl _) exactSum.eqSymm
    (masked_precision a.p k (scaleLoss a.p D d L) (unitScale a.p D d L c) _ _ (succ H)
      d (networkDegree a b A J L R) j hp (unit_scale_net _ _ _ _ _ hp hc) high red)

#print axioms network_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
