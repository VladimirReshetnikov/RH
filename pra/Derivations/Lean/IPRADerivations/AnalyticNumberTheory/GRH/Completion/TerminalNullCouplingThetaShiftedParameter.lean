import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGeneratorVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedRoot
import IPRADerivations.Algebra.FiniteSeries.ShiftedSquareRoot

/-! # A common monic algebra for a parameter and a quadratic extension

To obtain X^D = p u and γ² = X − 1 at once, prescribe γ^(2D)
using the lower terms of (γ² + 1)^D. Those are computed before
the relation is chosen, in an auxiliary packet of the same width. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open MonicBasis (generator_power unit_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shiftedVector (q p D u : PTm n) : PTm n :=
  let F := two*D
  let γ := MonicBasis.basis q F one
  let B := coeffScale q F p (coeffScale q F u (MonicBasis.basis q F zero))
  let L := shiftedLower q F (weightedRoot q p u) zero γ D
  coeffAdd q F B (coeffScale q F (pred q) L)
ipra_subst shiftedVector [MonicBasis.subst_basis,subst_coeffScale,subst_shiftedLower,subst_weightedRoot,subst_coeffAdd]

def shiftedRelation (q p D u : PTm n) : PTm n :=
  generatorRelation q (two*D) (shiftedVector q p D u)
ipra_subst shiftedRelation [subst_generatorRelation,subst_shiftedVector]

def shiftedParameter (q p D S u : PTm n) :=
  shiftedSquare q (two*D) (shiftedRelation q p D u) S (MonicBasis.basis q (two*D) one)
ipra_subst shiftedParameter [subst_shiftedSquare,subst_shiftedRelation,MonicBasis.subst_basis]

theorem shifted_relation_lt (q p D u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (shiftedRelation q p D u) (pw q (two*D)) :=
  generator_relation_lt q (two*D) (shiftedVector q p D u) hq

theorem doubled_degree (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le two (two*D) :=
  le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two hD)

theorem monic_even_agreement (q D R S r s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q (two*D))) (hr : Γ ⊢[PRAAx] lt r (pw q (two*D))) :
    Γ ⊢[PRAAx] evenAgreement q (two*D) R S r s (MonicBasis.basis q (two*D) one) (MonicBasis.basis q (two*D) one) D := by
  have hF := doubled_degree D hD
  unfold evenAgreement
  ipra_enter [hi] with [hq,hF,hR,hr] using [subst_coeffPower,MonicBasis.subst_basis,pw]
  have hit := Order.mul_lt_mul_left Common.one_le_two hi
  ipra_scope j sh Δ shifting [q,D,R,S,r,s]
  exact (generator_power q' (two*D') R' S' (two*j) hq hF hR hit).eqTrans
    (generator_power q' (two*D') r' s' (two*j) hq hF hr hit).eqSymm

theorem shifted_parameter_power (q p D S u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) :
    let F := two*D
    let R := shiftedRelation q p D u
    Γ ⊢[PRAAx] coeffPower q F R S (shiftedParameter q p D S u) D ≐
      coeffScale q F p (coeffScale q F u (coeffUnit q F R S)) := by
  intro F R
  have pos := le_trans Common.one_le_two hq
  have hF := doubled_degree D hD
  have dim := le_trans Common.one_le_two hF
  have hR := shifted_relation_lt q p D u pos
  have hr := weighted_root_lt q p F u pos dim
  have low := monic_even_agreement q D R S (weightedRoot q p u) zero hq hD hR hr
  refine Prf.eqTrans ?_ (scalar_right_congr q F p (scalar_right_congr q F u
    (unit_basis q F R S hq dim hR).eqSymm))
  let γ := MonicBasis.basis q F one
  let B := coeffScale q F p (coeffScale q F u (MonicBasis.basis q F zero))
  exact shifted_square_root q D R S (weightedRoot q p u) zero γ γ B hq dim hR hr low
    (one_scaled _ _ _ _ pos) (generator_vector q F S (shiftedVector q p D u) hq hF)

#print axioms shifted_relation_lt
#print axioms doubled_degree
#print axioms monic_even_agreement
#print axioms shifted_parameter_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
