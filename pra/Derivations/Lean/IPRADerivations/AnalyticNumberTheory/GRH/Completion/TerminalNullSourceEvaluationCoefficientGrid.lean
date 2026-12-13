import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateData
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-! A completed interpolation row recovers the spaced coefficient of any polynomial
realizing its observations. Multiplication by the spacing gate absorbs recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_congr_bounded sum_multiply)
open MinorLift (gate subst_gate spaced subst_spaced kernel subst_kernel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open TerminalFillingPolynomialRows (bufferDegree)
open TerminalFillingPaddedCoefficients (interpolate_coefficient)
open private contributionBody from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observedBy (X D s P U : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift U)) ⟶
    observation (Syn.shift X) (Syn.shift D) (Syn.shift s) (var 0) ≐
      evaluate (Syn.shift P) (gridPoint (var 0)))
ipra_subst observedBy [Syn.subst_shift,Syn.shift_subst]

theorem spaced_coeff_sum (W j U P H : PTm n)
    (len : Γ ⊢[PRAAx] length P ≐ succ H)
    (deg : Γ ⊢[PRAAx] le H U) (hj : Γ ⊢[PRAAx] le (quo j W) U) :
    Γ ⊢[PRAAx] MinorLift.spaced W j P H ≐
      GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.multiplyBody contributionBody)
        (succ U) (pairT (gate W j) (pairT P (pairT U (quo j W)))) := by
  have e : Γ ⊢[PRAAx] bufferDegree P ≐ H := (congrPred len).eqTrans (pred_succ _)
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _).eqSymm
  refine (qmul_congr (.eqRefl _) (ImageReadout.read_degree _ _ _ len).eqSymm).eqTrans ?_
  refine (qmul_recode_right _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) ?_)
  exact interpolate_coefficient P U _ (len.eqTrans (congrSucc e.eqSymm))
    (le_congr e.eqSymm (.eqRefl _) deg) hj

theorem interpolation_eq_spaced (W j U X D s P H : PTm n)
    (len : Γ ⊢[PRAAx] length P ≐ succ H)
    (deg : Γ ⊢[PRAAx] le H U) (hj : Γ ⊢[PRAAx] le (quo j W) U)
    (obs : Γ ⊢[PRAAx] observedBy X D s P U) :
    Γ ⊢[PRAAx] interpolation W j U X D s ≐ MinorLift.spaced W j P H := by
  refine Prf.eqTrans ?_ (spaced_coeff_sum W j U P H len deg hj).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded interpolationBody _ _ _ _ ?_
  ipra_enter [hu] using [subst_interpolationData,subst_gate,subst_pairT]
  refine (interpolation_body_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (MinorLift.term_at _ _ _ _ _).eqSymm)
  exact qmul_congr (.eqRefl _) (obs.allOpen.wk.impE hu)

#print axioms spaced_coeff_sum
#print axioms interpolation_eq_spaced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
