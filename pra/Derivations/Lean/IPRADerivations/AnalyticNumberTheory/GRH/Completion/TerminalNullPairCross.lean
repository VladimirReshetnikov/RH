import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairRepresentation

/-! An exact rational value identity after scaling implies the signed
congruence. Only the positive denominator of the normalized product
is cancelled, and no modular inverse is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (scaled_represents)

theorem represented_signed_match (p H c D y : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] represents y (ZT.ofNat c*a) D) :
    Γ ⊢[PRAAx] matchesSignedJet p H c D y a := by
  have z : ZT.toZ Γ (ZT.ofNat (denominatorOf y)*(ZT.ofNat c*a) - numeratorOf y*ZT.ofNat D) =
      ZT.toZ Γ (ZT.ofNat zero) := by
    rw [ZT.toZ_sub,← ZT.toZ_eq h,ZT.toZ_mul]
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  exact dvd_congr ((zabs_congr z).eqTrans (zabs_ofNat _)).eqSymm (rem_zero _)

#print axioms represented_signed_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
