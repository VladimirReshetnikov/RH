import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedEmbedding
import IPRADerivations.Algebra.FiniteSeries.ShiftedPowers

/-! # Double a monic presentation with an arbitrary defining relation

For X = Y² + 1 and X^D = A(X), substitute in the D coefficients
of A before subtracting the lower part of (Y² + 1)^D. Both
calculations use the auxiliary relation Y^(2D) = 0. Agreement
below degree 2D transfers the result to the new presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubleParameter (q D r s : PTm n) :=
  shiftedSquare q (two*D) r s (MonicBasis.basis q (two*D) one)
ipra_subst doubleParameter [subst_shiftedSquare,MonicBasis.subst_basis]

def doubleValue (q D A : PTm n) :=
  monicEval q (two*D) zero zero (doubleParameter q D zero zero) D A
ipra_subst doubleValue [subst_monicEval,subst_doubleParameter]

def doubleVector (q D A : PTm n) :=
  let F := two*D
  let L := shiftedLower q F zero zero (MonicBasis.basis q F one) D
  coeffAdd q F (doubleValue q D A) (coeffScale q F (pred q) L)
ipra_subst doubleVector [subst_coeffAdd,subst_doubleValue,subst_coeffScale,
  subst_shiftedLower,MonicBasis.subst_basis]

def doubleRelation (q D A : PTm n) := generatorRelation q (two*D) (doubleVector q D A)
ipra_subst doubleRelation [subst_generatorRelation,subst_doubleVector]

theorem double_relation_lt (q D A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (doubleRelation q D A) (pw q (two*D)) :=
  generator_relation_lt _ _ _ hq

theorem double_value_eq (q D r s A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    Γ ⊢[PRAAx] monicEval q (two*D) r s (doubleParameter q D r s) D A ≐ doubleValue q D A := by
  have dim := le_trans Common.one_le_two (doubled_degree D hD)
  have hz := pw_one_le (le_trans Common.one_le_two hq) (two*D)
  have low := monic_even_agreement q D r s zero zero hq hD hr hz
  refine fold_congr monicEvalTerm monicEvalTerm q (two*D) D _ _ ?_
  ipra_enter [hi] with [hq,dim,hr,hz,low] using
    [subst_crossData,subst_doubleParameter,subst_evenAgreement,MonicBasis.subst_basis,pw]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm)
  exact scalar_right_congr _ _ _ (shifted_powers_agree _ _ _ _ _ _ _ _ _ _ hq dim hr hz low hi)

theorem double_parameter_power (q D A s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let r := doubleRelation q D A
    let X := doubleParameter q D r s
    Γ ⊢[PRAAx] monicEval q F r s X D A ≐ monicPower q F r s X D := by
  intro F r X
  have pos := le_trans Common.one_le_two hq
  have dim := doubled_degree D hD
  have hr := double_relation_lt q D A pos
  have hz := pw_one_le pos F
  have low := monic_even_agreement q D r s zero zero hq hD hr hz
  let Y := MonicBasis.basis q F one
  refine (double_value_eq q D r s A hq hD hr).eqTrans (Prf.eqSymm ?_)
  exact shifted_square_root q D r s zero zero Y Y (doubleValue q D A) hq
    (le_trans Common.one_le_two dim) hr hz low (monic_eval_reduced _ _ _ _ _ _ _ pos)
    (generator_vector q F s (doubleVector q D A) hq dim)

#print axioms double_relation_lt
#print axioms double_value_eq
#print axioms double_parameter_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
