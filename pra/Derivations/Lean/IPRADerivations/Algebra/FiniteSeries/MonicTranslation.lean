import IPRADerivations.Algebra.FiniteSeries.MonicShift
import IPRADerivations.Algebra.FiniteSeries.ScalarShiftRoot

/-! # Simultaneous relations X = Y² + δ and Xᴰ = pu -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (doubled_degree)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation generator_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot weighted_root_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def translatedVector (q p D u δ : PTm n) :=
  let F := two*D
  let Y := basis q F one
  prescribedVector q p D u (translatedLower q F (weightedRoot q p u) zero Y δ D)
omit [Coefficients] in
ipra_subst translatedVector [subst_prescribedVector, subst_basis, subst_translatedLower, subst_weightedRoot]

def translatedRelation (q p D u δ : PTm n) :=
  generatorRelation q (two*D) (translatedVector q p D u δ)
omit [Coefficients] in
ipra_subst translatedRelation [subst_generatorRelation, subst_translatedVector]

def translatedParameter (q p D S u δ : PTm n) :=
  translatedSquare q (two*D) (translatedRelation q p D u δ) S (basis q (two*D) one) δ
omit [Coefficients] in
ipra_subst translatedParameter [subst_translatedSquare, subst_translatedRelation, subst_basis]

theorem translated_relation_lt (q p D u δ : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (translatedRelation q p D u δ) (pw q (two*D)) :=
  generator_relation_lt q (two*D) (translatedVector q p D u δ) hq

theorem translated_parameter_power [MonicCoefficients] [CoordinateCoefficients] [ModularCoefficients]
    (q p D S u δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let R := translatedRelation q p D u δ
    Γ ⊢[PRAAx] coeffPower q F R S (translatedParameter q p D S u δ) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S)) := by
  intro F R
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two (doubled_degree D hD)
  have hR := translated_relation_lt q p D u δ pos
  have hr := weighted_root_lt q p F u pos dim
  have low := monic_even_agreement q D R S (weightedRoot q p u) zero hq hD hR hr
  exact prescribed_power q p D S u (coeffScalar q F R S δ)
    (coeffScalar q F (weightedRoot q p u) zero δ) hq hD
    (translated_row_congr _ _ _ _ _ _ _ _ δ _ _ hq dim hR hr low)

#print axioms translated_relation_lt
#print axioms translated_parameter_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
