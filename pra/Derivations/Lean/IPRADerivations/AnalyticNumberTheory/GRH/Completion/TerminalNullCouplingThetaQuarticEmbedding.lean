import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDoubleEmbedding
import IPRADerivations.Algebra.FiniteSeries.SplitChain
import IPRADerivations.Algebra.FiniteSeries.LinearChain

/-! # Two successive quadratic extensions of a weighted packet

Write X = Y² + 1 and Y = Z² + 1. Compute the second relation from
the first, then evaluate in order and retract in reverse order.
No irreducibility assumption is needed for these identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_eval_scales (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homNatScale monicEvalBody q F q J (monicEvalData q J r s X F) := by
  unfold homNatScale homScale
  ipra_enter with [hq] using [subst_inst2,subst_monicEvalData,subst_coeffScale]
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  exact (monic_eval_scale _ _ _ _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm)

def quarticEmbedding := coeffChain monicEvalBody monicEvalBody
def quarticRetraction := coeffChain evenRetraction evenRetraction

def quarticData (q p D s t u : PTm n) :=
  pairT (shiftedData q p D s u) (doubleData q (two*D) (shiftedRelation q p D u) s t)
ipra_subst quarticData [subst_shiftedData,subst_doubleData,subst_shiftedRelation]

def quarticReturn (q p D S s u : PTm n) :=
  pairT (evenShiftData q (two*D) (shiftedRelation q p D u) s)
    (evenShiftData q D (weightedRoot q p u) S)
ipra_subst quarticReturn [subst_evenShiftData,subst_shiftedRelation,subst_weightedRoot]

theorem quartic_split_linear (q p D S s t u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let J := two*D
    let r := shiftedRelation q p D u
    let T := doublePacket q J r s
    let x := quarticData q p D s t u
    let y := quarticReturn q p D S s u
    Γ ⊢[PRAAx] splitCoeffMap quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      coeffLinear quarticEmbedding quarticRetraction q D R S (two*J) T t x y ⋏
      homNatScale quarticEmbedding q D q (two*J) x := by
  intro R J r T x y
  have pos := le_trans Common.one_le_two hq
  have hJ := doubled_degree D (le_trans Common.one_le_two hD)
  have a := shifted_split_linear q p D S u s hq hD
  have b := double_split_linear q J r s t hq hJ (shifted_relation_lt _ _ _ _ pos)
  have c := monic_eval_scales q J r s (shiftedParameter q p D s u) D pos
  have e := monic_eval_scales q (two*J) T t (doubleParameter q J T t) J pos
  exact .andI (split_coeff_chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₁ b.andE₁
    (hom_nat_scale_at _ _ _ _ _ _ one c))
    (.andI (coeff_chain_linear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a.andE₂ b.andE₂)
      (coeff_chain_scale _ _ _ _ _ _ _ _ _ _ c e))

#print axioms monic_eval_scales
#print axioms quartic_split_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
