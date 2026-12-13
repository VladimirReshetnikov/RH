import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSummand
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageExact

/-! Each combined polynomial is multiplied by a fixed Gaussian scalar.
It contains the direction factor and the same padded retained word as in the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (setup subst_setup)
open MinorSite (sumBody sumData subst_sumData sum_body_at subst_valid)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open GaussianRationalHorner (qmul subst_qmul qzero evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open MinorAxis (directions subst_directions factors subst_factors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def context (T D Z Q : PTm n) := pairT (pairT T D) (pairT Z Q)
ipra_subst context

def fixed (T D Z Q w : PTm n) := qmul (factors T D Q) (scalar D Z Q w)
ipra_subst fixed

def weights : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  fixed (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

theorem weight_at (T D Z Q w : PTm n) :
    Γ ⊢[PRAAx] ImageReadout.scalar weights w (context T D Z Q) ≐ fixed T D Z Q w := by
  unfold ImageReadout.scalar
  ipra_eval [weights,context,subst_fixed]

def parameters (T D Z Q b : PTm n) :=
  ImageReadout.data (family T D Q) b (width D Q) (context T D Z Q)
ipra_subst parameters [ImageReadout.subst_data]

theorem weighted_at (T D Z Q b z w : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] inst2 (multiplyBody sumBody) w (pairT (factors T D Q)
      (sumData (active T D Q b z) D Z Q)) ≐
        inst2 (ImageReadout.samples weights) w (pairT z (parameters T D Z Q b)) := by
  refine (multiply_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (ImageReadout.sample_at weights _ _ _ _ _ _).eqSymm)
  refine (qmul_congr (.eqRefl _) (summand T D Z Q b z w h ok hw)).eqTrans ?_
  refine (qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqTrans ?_
  exact (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm.eqTrans
    (qmul_congr (weight_at _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms weight_at
#print axioms weighted_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
