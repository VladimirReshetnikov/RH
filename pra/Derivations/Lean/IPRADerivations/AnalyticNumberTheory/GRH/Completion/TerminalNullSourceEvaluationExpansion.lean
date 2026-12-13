import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationTerm

/-! Read the ascending coefficient sum with all positions past the horizon padded by zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply canonical_axis_roundtrip)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalJetDivisibility (coefficient subst_coefficient)
open VectorJet (residue subst_residue)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr sum_canonical)
open GaussianRationalHorner (evaluate)
open GaussianRationalSyntheticDivision (qmul_zero_left qadd_congr)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside
  exponent_outside)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_polynomial_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P D z : PTm n) := pairT P (pairT D z)
ipra_subst data

def body : PTm 2 :=
  qmul (exponentCoefficient (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (power (sndT (sndT (var 1))) (var 0))

theorem body_at (P D z i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data P D z) ≐
      qmul (exponentCoefficient P D i) (power z i) := by
  ipra_eval [body,data,subst_qmul,subst_exponentCoefficient,subst_power]

theorem expansion (P D z : PTm n) (h : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] evaluate P z ≐ sum body (succ D) (data P D z) := by
  refine (GaussianBivariatePowerExpansion.evaluate_power_sum P D z h).eqTrans
    (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [hi] using [subst_data,GaussianRationalPowerExpansion.subst_data]
  exact (GaussianRationalPowerExpansion.term_body_at _ _ _ _).eqTrans
    ((qmul_congr (exponent_inside _ _ _ (Order.le_of_lt_succ hi)).eqSymm (.eqRefl _)).eqTrans
      (body_at _ _ _ _).eqSymm)

theorem extend (P D z a : PTm n) :
    Γ ⊢[PRAAx] sum body (succ D + a) (data P D z) ≐ sum body (succ D) (data P D z) := by
  ipra_induct a using [subst_sum,subst_data]
  · exact sum_index_congr _ (add_zero _) (.eqRefl _)
  · ipra_step [ih] using [subst_sum,subst_data]
    ipra_scope i sh Δ shifting [P,D,z]
    have e := (body_at (Γ := Δ) P' D' z' (succ D' + i)).eqTrans
      ((qmul_congr (exponent_outside _ _ _ (le_add_right _ _)) (.eqRefl _)).eqTrans
        (qmul_zero_left _))
    exact (sum_index_congr body (add_succ _ _) (.eqRefl _)).eqTrans
      ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans ((qadd_congr ih e).eqTrans
        (GaussianReciprocalHorner.qadd_zero_right _ (sum_canonical _ _ _))))

theorem padded (P D J z : PTm n) (h : Γ ⊢[PRAAx] length P ≐ succ D)
    (wide : Γ ⊢[PRAAx] lt D J) :
    Γ ⊢[PRAAx] evaluate P z ≐ sum body J (data P D z) :=
  (expansion P D z h).eqTrans ((extend P D z (monus J (succ D))).eqSymm.eqTrans
    (sum_index_congr _ (eq_add_of_le wide).eqSymm (.eqRefl _)))

#print axioms body_at
#print axioms expansion
#print axioms extend
#print axioms padded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
