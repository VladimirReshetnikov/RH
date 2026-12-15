import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.ShiftedPowers
import IPRADerivations.Algebra.FiniteSeries.ScalarShiftRoot

/-! # Substitute X = Y² + δ in an arbitrary monic presentation

For X^D = A(X), substitute Y² + δ in the D coefficients
of A before subtracting the lower part of (Y² + δ)^D. Both
calculations use the auxiliary relation Y^(2D) = 0. Agreement
below degree 2D transfers the result to the new presentation. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def squareParameter (q D r s δ : PTm n) :=
  translatedSquare q (two*D) r s (basis q (two*D) one) δ
omit [Coefficients] in
ipra_subst squareParameter [subst_translatedSquare,subst_basis]

def squareValue (q D A δ : PTm n) :=
  packedEval q (two*D) zero zero (squareParameter q D zero zero δ) D A
omit [Coefficients] in
ipra_subst squareValue [subst_packedEval,subst_squareParameter]

def squareVector (q D A δ : PTm n) :=
  let F := two*D
  let L := translatedLower q F zero zero (basis q F one) δ D
  coeffAdd q F (squareValue q D A δ) (coeffScale q F (pred q) L)
omit [Coefficients] in
ipra_subst squareVector [subst_coeffAdd,subst_squareValue,subst_coeffScale,
  subst_translatedLower,subst_basis]

def squareRelation (q D A δ : PTm n) := generatorRelation q (two*D) (squareVector q D A δ)
omit [Coefficients] in
ipra_subst squareRelation [subst_generatorRelation,subst_squareVector]

theorem square_relation_lt (q D A δ : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (squareRelation q D A δ) (pw q (two*D)) :=
  generator_relation_lt _ _ _ hq

theorem square_value_eq [MonicCoefficients] (q D r s A δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    Γ ⊢[PRAAx] packedEval q (two*D) r s (squareParameter q D r s δ) D A ≐ squareValue q D A δ := by
  have dim := le_trans Common.one_le_two (doubled_degree D hD)
  have hz := pw_one_le (le_trans Common.one_le_two hq) (two*D)
  have low := monic_even_agreement q D r s zero zero hq hD hr hz
  refine fold_congr packedEvalTerm packedEvalTerm q (two*D) D _ _ ?_
  ipra_enter [hi] with [hq,dim,hr,hz,low] using
    [subst_crossData,subst_squareParameter,subst_evenAgreement,subst_basis,pw]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm)
  exact scalar_right_congr _ _ _ (translated_powers_agree _ _ _ _ _ _ _ _ _ _ _ hq dim hr hz low hi)

theorem square_parameter_power [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (q D A s δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let r := squareRelation q D A δ
    let X := squareParameter q D r s δ
    Γ ⊢[PRAAx] packedEval q F r s X D A ≐ coeffPower q F r s X D := by
  intro F r X
  have pos := le_trans Common.one_le_two hq
  have dim := doubled_degree D hD
  have hr := square_relation_lt q D A δ pos
  have hz := pw_one_le pos F
  have low := monic_even_agreement q D r s zero zero hq hD hr hz
  let Y := basis q F one
  refine (square_value_eq q D r s A δ hq hD hr).eqTrans (Prf.eqSymm ?_)
  exact translated_square_root q D r s zero zero Y Y δ (squareValue q D A δ) hq
    (le_trans Common.one_le_two dim) hr hz low (monic_eval_reduced _ _ _ _ _ _ _ pos)
    (generator_vector q F s (squareVector q D A δ) hq dim)

#print axioms square_relation_lt
#print axioms square_value_eq
#print axioms square_parameter_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
