import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairSchur
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairCross

/-! It suffices to identify the jet with a scaled pairing of the actual
input rationals and integer lifts. The statement allows arbitrary
denominators and arbitrary prime shifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf
  rowDenominator rowDenominator_positive subst_rowDenominator)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalArithmetic (represents subst_represents multiply subst_multiply)
open RationalRepresentations (represents_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalSignedCommonDenominator (sum_represents represented_normalize)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (rational_cross)
open RationalNormalForm (denominator_positive)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_congr zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem rational_schur_match (R : PTm 1) (f : ZB) (y H c t : PTm 1)
    (eq : Γ ⊢[PRAAx] rationalEq t (multiply (normalize (ZT.ofNat c) one) (a.rationalSchur R f y))) :
    Γ ⊢[PRAAx] matchesSignedJet a.p H c (rowDenominator R a.words) t (a.liftedSchur R f y) :=
  represented_signed_match _ _ _ _ _ _ (scaled_represents _ _ _ _ _ (a.rational_schur_represents R f y) eq)

#print axioms rational_schur_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
