import IPRADerivations.Algebra.DividedPowers.CurveEquations
import IPRADerivations.Algebra.DividedPowers.FactorialStep

/-! # Factorial agreement for every Taylor solution

The history computes all four factorial-scaled Taylor series, even if
the unscaled system has several solutions. The theorem does not assume
that division by a positive integer is available. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequencePrefix (same_through_at)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_initial (q F R S H N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (init : Γ ⊢[PRAAx] entry H zero ≐ curveInitial q F R S) :
    Γ ⊢[PRAAx] entry (factorialRows q F N H) zero ≐ curveInitial q F R S := by
  refine (factorial_row_at _ _ _ _ _ (zero_le _)).eqTrans ?_
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact (scalar_right_congr _ _ _ (readX_row init)).eqTrans (scalar_zero_vec _ _ _)
  · exact (scalar_right_congr _ _ _ (readY_row init)).eqTrans (scalar_zero_vec _ _ _)
  · exact (scalar_right_congr _ _ _ (readV_row init)).eqTrans (scalar_zero_vec _ _ _)
  · refine (scalar_right_congr _ _ _ (readT_row init)).eqTrans ?_
    ipra_rw [fact_zero] using [subst_coeffScale,fact]
    exact coeff_unit_one _ _ _ _ hq hF hR

theorem factorial_step (q F R S a b H N i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hb : Γ ⊢[PRAAx] coeffScale q F one b ≐ b)
    (hi : Γ ⊢[PRAAx] lt i N) (step : Γ ⊢[PRAAx] taylorStep q F R S a b H i) :
    Γ ⊢[PRAAx] entry (factorialRows q F N H) (succ i) ≐
      curveUpdate q F R S a b (factorialRows q F N H) i := by
  have pos := le_trans Common.one_le_two hq
  have le := le_of_lt hi
  dsimp only [taylorStep] at step
  ipra_rcases step as ⟨x,y,v,t⟩
  refine (factorial_row_at _ _ _ _ _ hi).eqTrans ?_
  refine Common.congrPairT (Common.congrPairT ?_ ?_) (Common.congrPairT ?_ ?_)
  · exact (factorial_scale_succ _ _ _ _ pos).eqSymm.eqTrans
      ((scalar_right_congr _ _ _ x).eqTrans (factorial_next_X _ _ _ _ _ _ _ _ pos hF le))
  · exact (factorial_scale_succ _ _ _ _ pos).eqSymm.eqTrans
      ((scalar_right_congr _ _ _ y).eqTrans (factorial_next_Y _ _ _ _ _ _ _ _ hq hF hR le))
  · exact (factorial_scale_succ _ _ _ _ pos).eqSymm.eqTrans
      ((scalar_right_congr _ _ _ v).eqTrans (factorial_next_V _ _ _ _ _ _ pos hb le))
  · exact (factorial_scale_succ _ _ _ _ pos).eqSymm.eqTrans
      ((scalar_right_congr _ _ _ t).eqTrans (factorial_next_T _ _ _ _ _ _ _ pos hF le))

theorem factorial_curve_equations {q F R S a b H N : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hb : Γ ⊢[PRAAx] coeffScale q F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations q F R S a b N H) :
    Γ ⊢[PRAAx] curveEquations q F R S a b N (factorialRows q F N H) := by
  refine .andI (factorial_initial _ _ _ _ _ _ hq hF hR ht.andE₁) ?_
  ipra_enter [hi] with [hq,hF,hR,hb,ht] using [subst_factorialRows,subst_taylorEquations,subst_coeffScale,pw]
  exact factorial_step _ _ _ _ _ _ _ _ _ hq hF hR hb hi (taylor_equations_at ht hi)

theorem factorial_agreement {q F R S a b H N i : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (hb : Γ ⊢[PRAAx] coeffScale q F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (curveHistory q F R S a b N) i ≐ scaledRow q F (fact i) H i := by
  have scaled := factorial_curve_equations hq hF hR hb ht
  have eq := curve_unique (curve_history_equations _ _ _ _ _ _ _) scaled
  exact (same_through_at eq hi).eqTrans (factorial_row_at _ _ _ _ _ hi)

#print axioms factorial_initial
#print axioms factorial_step
#print axioms factorial_curve_equations
#print axioms factorial_agreement

end LeanProofs.IPRA.Algebra.DividedPowers
