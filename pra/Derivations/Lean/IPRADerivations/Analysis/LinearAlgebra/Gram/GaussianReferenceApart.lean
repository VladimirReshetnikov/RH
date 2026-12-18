import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceMinorValue
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! A minor of magnitude at least 1/D gives a Gram determinant of magnitude at least 1/D². -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm)
open GaussianPositiveRealArithmetic (sign numerator natural_representation)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation)
open GaussianRationalMetric (squaredTolerance squared_tolerance_represents comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE transitive denominator_positive)
open RationalGaussianEmbedding (embed embed_from_representation)
open RationalSupMetric (denominatorOf)
open SpreadOrthogonalProjector (gram)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowIncreasing (increasingWordBit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem embed_lower (x A B : PTm n) (hx : Γ ⊢[PRAAx] sign x)
    (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] rationalLE (squaredTolerance A B) x) :
    Γ ⊢[PRAAx] lower (embed x) (A*A) (B*B) := by
  let N := numerator x
  let E := denominatorOf x
  have rep := natural_representation x hx
  have cmp := comparison_to_cleared _ _ _ _ _ _ (squared_tolerance_represents A B hb) rep h
  apply lower_from_representation _ (radiusNumerator N) E _ _ (denominator_positive _)
    (Common.one_le_mul _ _ hb hb) (embed_from_representation _ _ _ rep)
  exact le_congr (by ipra_ring)
    ((by ipra_ring : Γ ⊢[PRAAx] N*(B*B)*(N*(B*B)) ≐ (B*B)*(B*B)*(N*N)).eqTrans
      (congrMul (.eqRefl _) (radius_numerator_norm N).eqSymm)) (sq_le_sq cmp)

theorem gram_of_minor (Y b m u D : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] lt u (pw b m)) (inc : Γ ⊢[PRAAx] increasingWordBit b m u ≐ one)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] lower (minorDet Y b m u) one D) :
    Γ ⊢[PRAAx] lower (scalarDet (gram Y b m) m) one (D*D) := by
  have data := weighted_gram_real_nonnegative one Y b m zero hb
  have pos := nonnegative_of_lower _ _ (natCode_nonnegative zero) data.andE₂
  have floor := transitive h (minor_le_gram Y b m u hb hu inc)
  exact lower_congr data.andE₁.eqSymm (one_mul _) (.eqRefl _) (embed_lower _ one D pos hd floor)

#print axioms embed_lower
#print axioms gram_of_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (embed_lower gram_of_minor)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
