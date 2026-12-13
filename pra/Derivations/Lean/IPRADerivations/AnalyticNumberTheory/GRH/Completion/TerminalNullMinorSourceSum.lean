import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWeights

/-! Represent the entire sampled direction product by a fixed sum of
polynomials in the combined filling family. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (directions factors subst_factors setup subst_setup)
open MinorSite (sumBody sumData subst_sumData subst_valid)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem direction_sum (T D Z Q b z : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] directions (sample T Q b z) D Z Q ≐
      GaussianRationalFiniteSum.sum (ImageReadout.samples weights) (words D Q)
        (pairT z (parameters T D Z Q b)) := by
  refine (MinorAxis.directions_sum _ _ _ _ (setup_sample T D Q b z h) ok).eqTrans ?_
  refine (qmul_congr (factors_sample T D Q b z) (.eqRefl _)).eqTrans ?_
  refine (sum_multiply sumBody (factors T D Q) (words D Q)
    (sumData (active T D Q b z) D Z Q)).eqSymm.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hw] with [h,ok] using [subst_setup,subst_valid,subst_words,subst_parameters,
    subst_pairT,subst_active,subst_sumData,subst_factors]
  exact weighted_at _ _ _ _ _ _ _ h ok hw

theorem direction_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (let T := var 0
     let D := var 1
     let Z := var 2
     let Q := var 3
     let b := var 4
     let z := var 5
     setup T D Q ⟶ MinorSite.valid D Q ⟶ directions (sample T Q b z) D Z Q ≐
       GaussianRationalFiniteSum.sum (ImageReadout.samples weights) (words D Q)
         (pairT z (parameters T D Z Q b))) :=
  closeUniv 6 (.impI (.impI (direction_sum _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

#print axioms direction_sum
#print axioms direction_sum_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
