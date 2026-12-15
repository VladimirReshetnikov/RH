import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot

/-! # A monic relation for a shifted square

Compute the lower row in a provisional quotient. Any translation whose
lower row agrees in the final quotient gives the prescribed top power. -/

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

def prescribedVector (q p D u L : PTm n) :=
  let F := two*D
  let B := coeffScale q F p (coeffScale q F u (basis q F zero))
  coeffAdd q F B (coeffScale q F (pred q) L)

omit [Coefficients] in
ipra_subst prescribedVector [subst_basis, subst_coeffScale, subst_coeffAdd]

theorem prescribed_power [MonicCoefficients] [CoordinateCoefficients] [ModularCoefficients]
    (q p D S u A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (same :
      let F := two*D
      let Y := basis q F one
      let r := weightedRoot q p u
      let L := row q F r zero (coeffPower q F r zero Y two) B D D
      let R := generatorRelation q F (prescribedVector q p D u L)
      Γ ⊢[PRAAx] row q F R S (coeffPower q F R S Y two) A D D ≐ L) :
    let F := two*D
    let Y := basis q F one
    let r := weightedRoot q p u
    let L := row q F r zero (coeffPower q F r zero Y two) B D D
    let R := generatorRelation q F (prescribedVector q p D u L)
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F (coeffPower q F R S Y two) A) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S)) := by
  intro F Y r L R
  have pos := le_trans Common.one_le_two hq
  have hF := doubled_degree D hD
  have dim := le_trans Common.one_le_two hF
  have hR := generator_relation_lt q F (prescribedVector q p D u L) pos
  refine Prf.eqTrans ?_ (scalar_right_congr q F p (scalar_right_congr q F u
    (unit_basis q F R S hq dim hR).eqSymm))
  exact square_sum_root q D R S r zero Y A (coeffPower q F r zero Y two) B _ hq dim hR same
    (one_scaled _ _ _ _ pos) (generator_vector q F S (prescribedVector q p D u L) hq hF)

#print axioms prescribed_power

def shiftedVector (q p D u : PTm n) :=
  let F := two*D
  let Y := basis q F one
  prescribedVector q p D u (shiftedLower q F (weightedRoot q p u) zero Y D)
omit [Coefficients] in
ipra_subst shiftedVector [subst_prescribedVector, subst_basis, subst_shiftedLower, subst_weightedRoot]

def shiftedRelation (q p D u : PTm n) :=
  generatorRelation q (two*D) (shiftedVector q p D u)
omit [Coefficients] in
ipra_subst shiftedRelation [subst_generatorRelation, subst_shiftedVector]

def shiftedParameter (q p D S u : PTm n) :=
  shiftedSquare q (two*D) (shiftedRelation q p D u) S (basis q (two*D) one)
omit [Coefficients] in
ipra_subst shiftedParameter [subst_shiftedSquare, subst_shiftedRelation, subst_basis]

theorem shifted_relation_lt (q p D u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (shiftedRelation q p D u) (pw q (two*D)) :=
  generator_relation_lt q (two*D) (shiftedVector q p D u) hq

theorem shifted_parameter_power [MonicCoefficients] [CoordinateCoefficients] [ModularCoefficients]
    (q p D S u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let R := shiftedRelation q p D u
    Γ ⊢[PRAAx] coeffPower q F R S (shiftedParameter q p D S u) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S)) := by
  intro F R
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two (doubled_degree D hD)
  have hR := shifted_relation_lt q p D u pos
  have hr := weighted_root_lt q p F u pos dim
  have low := monic_even_agreement q D R S (weightedRoot q p u) zero hq hD hR hr
  exact prescribed_power q p D S u (coeffUnit q F R S)
    (coeffUnit q F (weightedRoot q p u) zero) hq hD
    (shifted_row_congr _ _ _ _ _ _ _ _ _ _ hq dim hR hr low)

#print axioms shifted_relation_lt
#print axioms shifted_parameter_power

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
