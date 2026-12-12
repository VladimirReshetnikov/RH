import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCodeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealTrace

/-! Read the two Gram inequalities on integral scalar codes. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSignedBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero scalar_congr)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRootAlgebra (re_scale re_one)
open RationalIntegerNormalization (integerCode)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_neg signed_canonical
  code_denominator code_numerator recode_code)
open SpreadRealTrace (reads compare)
open SpreadNeighborCodeBound (small)
open SpreadNeighborGramGap (turn turn_congr)
open SpreadNeighborScalar (plus minus)
open SpreadNeighborIntegral (integer)
open GaussianTranslatedNonconstant (recode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural (C : PTm n) : Γ ⊢[PRAAx] reads (naturalPoint C) (ZT.ofNat C) one := by
  refine scalar_congr (.eqRefl _) (ZT.derive ?_) (.eqRefl _) (natural_point_represents C).andE₁
  simp only [ZT.toZ_ofNat,re_scale,re_one,_root_.mul_one]

theorem integral (a b : PTm n) : Γ ⊢[PRAAx] reads (signed a b) ⟨a,b⟩ one := by
  let z : ZT n := ⟨a,b⟩
  refine scalar_congr ((fst_pair _ _).eqTrans (recode_code z)).eqSymm (code_numerator z)
    (code_denominator z) (RationalRepresentations.represents_self _)

theorem upper (a b C : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (C+C)) (qadd (signed a b) (signed a b)))) :
    Γ ⊢[PRAAx] le (monus a b) C := by
  have e := positive_congr (SpreadNeighborGramGap.sub_congr (.eqRefl _) (signed_add a b a b)) h
  have r : Γ ⊢[PRAAx] le (a+a+zero) (C+C+(b+b)) :=
    SpreadRealTrace.compare _ _ _ _ _ (le_refl _) (natural _) (integral _ _) e
  apply Order.monus_le_of_le_add
  ipra_le! with [r]

theorem negative (a b : PTm n) :
    Γ ⊢[PRAAx] turn true (signed a b) ≐ signed b a :=
  (qadd_congr (.eqRefl qzero) (signed_neg a b)).eqTrans (qzero_add _ (signed_canonical _ _))

theorem entry {q C : PTm n} (h : Γ ⊢[PRAAx] integer q)
    (g : ∀ neg : Bool, Γ ⊢[PRAAx] positive (qsub (naturalPoint (C+C))
      (qadd (turn neg (recode q)) (turn neg (recode q))))) :
    Γ ⊢[PRAAx] small q C := by
  have a := g false
  have b := g true
  have e := (turn_congr true h).eqTrans (negative _ _)
  refine .andI (upper _ _ _ (positive_congr ?_ a)) (upper _ _ _ (positive_congr ?_ b))
  · exact SpreadNeighborGramGap.sub_congr (.eqRefl _) (qadd_congr h h)
  · exact SpreadNeighborGramGap.sub_congr (.eqRefl _) (qadd_congr e e)

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSignedBound
