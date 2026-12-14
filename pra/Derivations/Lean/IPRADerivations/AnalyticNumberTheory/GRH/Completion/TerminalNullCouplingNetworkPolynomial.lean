import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNetworkIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScaledRow

/-! Attach a prefactor monomial to the product and recover the two fields at its original term index. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def networkPolynomial (a : FamilyNetwork n) (H b d A J L R B : PTm n) :=
  attach a.p a.degree a.S H (substitutedExponent R (succ d) (slotCount a.Q b))
    B (networkBlocks a H b d A J L)

theorem polynomial_count (a : FamilyNetwork n) (H b d A J L R B : PTm n) :
    Γ ⊢[PRAAx] count (networkPolynomial a H b d A J L R B) ≐
      pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L) :=
  (count_attach _ _ _ _ _ _ _).eqTrans (network_count a H b d A J L)

theorem polynomial_vector (a : FamilyNetwork n) (H b d A J L R B t : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L))) :
    Γ ⊢[PRAAx] vector (networkPolynomial a H b d A J L R B) t ≐
      liftMul a.p a.degree a.S H B
        (bandProduct a.p a.degree a.S H (networkVectors a H b d A J L t) (repeatedCount a.p J L)) := by
  have hi := lt_congr (.eqRefl _) (network_count a H b d A J L).eqSymm ht
  refine (attach_term a.p a.degree a.S H (substitutedExponent R (succ d) (slotCount a.Q b))
    B _ t hp hF hi).sndE.eqTrans ?_
  exact HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _)
    (network_vector a H b d A J L t hp hF hW ht)

theorem polynomial_index (a : FamilyNetwork n) (H b d A J L R B t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hF : Γ ⊢[PRAAx] le one a.degree)
    (hW : Γ ⊢[PRAAx] le one (a.Q*b*pw (succ d) (slotCount a.Q b)))
    (ha : Γ ⊢[PRAAx] labelRange A L a.r)
    (ht : Γ ⊢[PRAAx] lt t (pw (a.Q*b*pw (succ d) (slotCount a.Q b)) (repeatedCount a.p J L)))
    (hw : Γ ⊢[PRAAx] lt w (pw a.degree (repeatedCount a.p J L))) :
    Γ ⊢[PRAAx] rowIndex a.p a.Q b a.degree (pw (succ d) (slotCount a.Q b))
      A J L R (slotCount a.Q b) d t w ≐ exponent (networkPolynomial a H b d A J L R B) t := by
  have hi := lt_congr (.eqRefl _) (network_count a H b d A J L).eqSymm ht
  refine Prf.eqTrans (congrAdd (network_index a H b d A J L t w hW ha ht hw).eqSymm (.eqRefl _)) ?_
  exact (attach_term a.p a.degree a.S H (substitutedExponent R (succ d) (slotCount a.Q b))
    B _ t hp hF hi).fstE.eqSymm

#print axioms polynomial_count
#print axioms polynomial_vector
#print axioms polynomial_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
