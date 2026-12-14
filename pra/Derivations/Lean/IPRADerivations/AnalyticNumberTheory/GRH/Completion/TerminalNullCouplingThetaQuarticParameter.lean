import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaQuarticEmbedding

/-! # Recover the ramification parameter after two doublings

The parameter in the exponential is ((Z² + 1)² + 1), where Z is
the last generator. Its power relation still has exponent D. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarticRelation (q p D s u : PTm n) :=
  doublePacket q (two*D) (shiftedRelation q p D u) s
ipra_subst quarticRelation [subst_doublePacket,subst_shiftedRelation]

def quarticParameter (q p D s t u : PTm n) :=
  let J := two*D
  let T := quarticRelation q p D s u
  shiftedSquare q (two*J) T t (doubleParameter q J T t)
ipra_subst quarticParameter [subst_shiftedSquare,subst_quarticRelation,subst_doubleParameter]

theorem map_shifted_square (f : PTm 2) (q D R S J r s x X : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (shiftedSquare q D R S X) x ≐ shiftedSquare q J r s (inst2 f X x) :=
  (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (sum_congr _ _ (coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom) hom.andE₂.andE₁)

theorem quartic_generator (q p D s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 quarticEmbedding (MonicBasis.basis q D one) (quarticData q p D s t u) ≐
      quarticParameter q p D s t u := by
  let J := two*D
  let r := shiftedRelation q p D u
  let T := quarticRelation q p D s u
  let x := doubleData q J r s t
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have hr := shifted_relation_lt q p D u (le_trans Common.one_le_two hq)
  have hom := (double_split_linear q J r s t hq hJ hr).andE₁.andE₂.andE₂.andE₁
  refine (coeff_chain_at monicEvalBody monicEvalBody _ _ x).eqTrans ?_
  refine (congrInst2 monicEvalBody (shifted_generator q p D s u hq hD) (.eqRefl _)).eqTrans ?_
  refine (map_shifted_square monicEvalBody q J r s (two*J) T t x (MonicBasis.basis q J one) hom).eqTrans ?_
  exact sum_congr _ _ (coeff_power_congr _ _ _ _ (double_generator q J r s t hq hJ) (.eqRefl _))
    (.eqRefl _)

theorem quartic_parameter_power (q p D s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let K := two*(two*D)
    let T := quarticRelation q p D s u
    let X := quarticParameter q p D s t u
    Γ ⊢[PRAAx] coeffPower q K T t X D ≐ coeffScale q K p (coeffScale q K u (coeffUnit q K T t)) := by
  intro K T X
  let R := weightedRoot q p u
  let x := quarticData q p D s t u
  have pair := quartic_split_linear q p D zero s t u hq hD
  have hom := pair.andE₁.andE₂.andE₂.andE₁
  have scale := pair.andE₂.andE₂
  refine (coeff_power_congr _ _ _ _ (quartic_generator q p D s t u hq hD).eqSymm (.eqRefl D)).eqTrans ?_
  refine (coeff_map_power quarticEmbedding q D R zero q K T t x _ D hom).eqSymm.eqTrans ?_
  refine (congrInst2 quarticEmbedding (weighted_root_power q p D zero u hq hD) (.eqRefl x)).eqTrans ?_
  refine (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ p scale)).eqTrans ?_
  exact scalar_right_congr _ _ _ ((coeff_map_scale _ _ _ _ _ _ _ _ _
    (hom_nat_scale_at _ _ _ _ _ _ u scale)).eqTrans (scalar_right_congr _ _ _ hom.andE₂.andE₁))

#print axioms map_shifted_square
#print axioms quartic_generator
#print axioms quartic_parameter_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
