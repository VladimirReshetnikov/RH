import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReferenceSummand

/-! A single increasing row selection contributes its full squared minor, with unit weight and without a factorial loss. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMatrixFiniteSums (scalarData)
open GaussianRationalHorner (scalar_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalMetric (comparison_of_cleared qnormSq qnormSq_represents)
open GaussianScalarDeterminant (scalarDet)
open ComplexLogarithmRemainder (normSq)
open RationalArgmin (rationalLE transitive)
open RationalGaussianEmbedding (native)
open TerminalRowOrdering (rowProduct subst_rowProduct row_product_zero row_product_succ)
open TerminalRowWeightedCauchyBinet (weightedBody weighted_body_represents)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowMultiplicity (digitRows)
open TerminalRowIncreasing (increasingWordBit)
open TerminalRowMinor (rowMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_product_one (P m x : PTm n) : Γ ⊢[PRAAx] rowProduct one P m x ≐ one := by
  ipra_induct m using [subst_rowProduct]
  · exact row_product_zero one _ _
  · ipra_step [ih]
    refine (row_product_succ one _ _ _).eqTrans ((congrMul ih ?_).eqTrans (one_mul one))
    simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
    exact .eqRefl _

def minorDet (A b m u : PTm n) := scalarDet (rowMinor A (digitRows b m u) m) m

theorem minor_le_gram (A b m u : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hu : Γ ⊢[PRAAx] lt u (pw b m)) (inc : Γ ⊢[PRAAx] increasingWordBit b m u ≐ one) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (minorDet A b m u)) (determinantValue one A b m zero) := by
  let d := minorDet A b m u
  let t := inst2 (weightedBody one) u (scalarData A zero m b)
  have h := weighted_body_represents one A b m zero u hb inc
  have E := Common.one_le_mul _ _ (raw_den_positive (Γ := Γ) d) (raw_den_positive d)
  have re : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT t)
      (ZT.ofNat (normSq (rawGaussian d))) (rawDen d*rawDen d) := by
    refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) h.andE₁
    apply ZT.derive
    simp only [native, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_ofNat]
    exact natEq ((congrMul (row_product_one (digitRows b m u) m zero)
      (.eqRefl (normSq (rawGaussian d)))).eqTrans (one_mul _))
  exact transitive (comparison_of_cleared _ _ _ _ _ _ E E
    (qnormSq_represents d _ _ (raw_den_positive _) (raw_represents d)) re
    (le_congr (mul_comm _ _) (.eqRefl _) (le_refl _))) (summand_le one A b m zero u hb hu)

#print axioms row_product_one
#print axioms minor_le_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

namespace LeanProofs.IPRA.Analysis.GaussianReferenceGram

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
  (row_product_one minorDet minor_le_gram)

end LeanProofs.IPRA.Analysis.GaussianReferenceGram
