import IPRADerivations.Analysis.LinearAlgebra.Gram.CrossGramBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramInverseBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedMagnitude
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # A determinant floor from a rectangular dual

Cauchy–Schwarz bounds the squared cross determinant by the product
of the two Gram determinants. An upper bound for one and a lower
bound for the cross determinant give a lower bound for the other. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianGramEstimates

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianBoundedInverseApartness (lower_near_one)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianScalarIdentityDeterminant (identityTable)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarDeterminant (scalarDet)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (embedded_upper embedded_lower)
open RationalSupMetric (denominatorOf numeratorOf)
open SpreadOrthogonalProjector (gram)
open TerminalCrossGramCauchySchwarz (cross_gram_cleared)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowGramVariation (entriesBounded)
open TerminalRowMinorGram (crossGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cross_lower {X Y b m D M : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] bounded (scalarDet (gram X b m) m) M one)
    (low : Γ ⊢[PRAAx] lower (scalarDet (crossGram one X Y b m zero) m) one D) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (D*D*M) := by
  let y := determinantValue one Y b m zero
  have ex := (weighted_gram_real_nonnegative one X b m zero hb).andE₁
  have ey := (weighted_gram_real_nonnegative one Y b m zero hb).andE₁
  have d := Common.one_le_mul _ _ hd hd
  have upper := embedded_upper (le_refl _) (bound_congr ex (.eqRefl _) (.eqRefl _) cap)
  have c := cross_gram_cleared one X Y b m zero M one (zabs (numeratorOf y)) (denominatorOf y)
    (one*one) (D*D) hb (le_refl _) (denominator_positive y) d upper (le_abs y) low
  exact lower_congr ey.eqSymm (.eqRefl _) (.eqRefl _)
    (embedded_lower (Common.one_le_mul _ _ d hm) (le_congr (by ipra_ring) (by ipra_ring) c))

def dualDenominator (b m H : PTm n) := two*two*detCap m (gramRadius b H)

theorem dual_floor {X Y b m H : PTm n} (hb : Γ ⊢[PRAAx] le one b)
    (x : Γ ⊢[PRAAx] entriesBounded X b m H)
    (near : Γ ⊢[PRAAx] entryDistances (crossGram one X Y b m zero) (identityTable m)
      m one (tolerance m)) :
    Γ ⊢[PRAAx] le one (dualDenominator b m H) ⋏
      lower (scalarDet (gram Y b m) m) one (dualDenominator b m H) := by
  have hc : Γ ⊢[PRAAx] le one (detCap m (gramRadius b H)) := le_add_left _ _
  have cap := det_bound _ _ _ (Common.one_le_succ _) (gram_radius _ _ _ _ x)
  exact .andI (Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two) hc)
    (cross_lower hb Common.one_le_two hc cap (lower_near_one _ (det_near_one _ _ near)))

#print axioms cross_lower
#print axioms dual_floor

end LeanProofs.IPRA.Analysis.GaussianGramEstimates
