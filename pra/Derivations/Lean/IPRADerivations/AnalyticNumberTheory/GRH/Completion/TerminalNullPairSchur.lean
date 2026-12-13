import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairRepresentation

/-! The Schur pairing with signed determinant lifts is a sum of products
of the original rational entries. Its value is the exact signed sum over
the common denominator. -/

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

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

def rationalSchur (R : PTm 1) (f : ZB) (y : PTm 1) :=
  pairRow (integerLiftBody f) a.words (padded a.Q a.base a.records R) y

theorem rational_schur_represents (R : PTm 1) (f : ZB) (y : PTm 1) :
    Γ ⊢[PRAAx] represents (a.rationalSchur R f y) (a.liftedSchur R f y) (rowDenominator R a.words) :=
  padded_pair_represents a.Q a.base a.records R f y

theorem rational_schur_normalize (R : PTm 1) (f : ZB) (y : PTm 1) :
    Γ ⊢[PRAAx] a.rationalSchur R f y ≐ normalize (a.liftedSchur R f y) (rowDenominator R a.words) :=
  represented_normalize _ _ _ (Common.one_le_of_pos (rowDenominator_positive R a.words))
    (RationalFiniteSum.sum_well_formed _ _ _) (a.rational_schur_represents R f y)

#print axioms rational_schur_represents
#print axioms rational_schur_normalize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
