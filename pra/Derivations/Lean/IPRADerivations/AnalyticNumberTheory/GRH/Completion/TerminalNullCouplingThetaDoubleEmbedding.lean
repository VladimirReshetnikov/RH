import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDoubleRelation

/-! # A split quadratic extension over any monic packet

Start with a bounded relation in dimension D. The new generator
Y satisfies Y² + 1 = X, where X is the image of the old generator.
Keeping the even powers and substituting X − 1 gives a linear
left inverse on normalized coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doublePacket (q D R S : PTm n) :=
  doubleRelation q D (generatorPower q D R S D)
ipra_subst doublePacket [subst_doubleRelation,subst_generatorPower]

def doubleData (q D R S s : PTm n) :=
  let r := doublePacket q D R S
  monicEvalData q (two*D) r s (doubleParameter q D r s) D
ipra_subst doubleData [subst_monicEvalData,subst_doublePacket,subst_doubleParameter]

theorem double_generator (q D R S s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 monicEvalBody (MonicBasis.basis q D one) (doubleData q D R S s) ≐
      doubleParameter q D (doublePacket q D R S) s := by
  let J := two*D
  let r := doublePacket q D R S
  let X := doubleParameter q D r s
  have hJ := le_trans Common.one_le_two (doubled_degree D (le_trans Common.one_le_two hD))
  have hr := double_relation_lt q D (generatorPower q D R S D) (le_trans Common.one_le_two hq)
  refine (monic_eval_at q J r s X D _).eqTrans ?_
  refine (monic_eval_basis q J r s X D one hq hJ hr hD).eqTrans ?_
  exact shifted_square_power_one q J r s (MonicBasis.basis q J one) hq hJ hr

theorem double_split_linear (q D R S s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    let r := doublePacket q D R S
    let x := doubleData q D R S s
    let y := evenShiftData q D R S
    Γ ⊢[PRAAx] splitCoeffMap monicEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear monicEvalBody evenRetraction q D R S (two*D) r s x y := by
  intro r x y
  have pos := le_trans Common.one_le_two hq
  have dim := le_trans Common.one_le_two hD
  have hr := double_relation_lt q D (generatorPower q D R S D) pos
  have hom := monic_eval_hom q D R S (two*D) r s (doubleParameter q D r s)
    hq hD hR (le_trans Common.one_le_two (doubled_degree D dim)) hr
    (double_parameter_power q D (generatorPower q D R S D) s hq dim)
  exact even_split_linear monicEvalBody q D R S r s x hq hD hR hr hom
    (double_generator q D R S s hq hD)

#print axioms double_generator
#print axioms double_split_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
