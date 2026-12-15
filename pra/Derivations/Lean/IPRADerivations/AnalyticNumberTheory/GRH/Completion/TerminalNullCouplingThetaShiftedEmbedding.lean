import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftedParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEval
import IPRADerivations.Algebra.FiniteSeries.ShiftedEmbedding

/-! # A split linear extension of each weighted packet

Evaluate at the shifted square and recover coefficients by keeping
the even powers of the new generator. The projection respects
multiplication by every original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable {n : ℕ} {Γ : List (Fm PTm n)}

export MonicCoefficients (monic_eval_hom monic_eval_weighted_root monic_eval_weighted_hom
  even_split_linear even_linear even_split even_retraction even_kills_image map_monic_eval)

def evenRetraction : PTm 2 := MonicCoefficients.evenRetraction

def evenShiftData (q D R S : PTm n) := MonicCoefficients.evenShiftData q D R S
ipra_subst evenShiftData [MonicCoefficients.subst_evenShiftData]

def shiftedData (q p D s u : PTm n) := MonicCoefficients.shiftedData q p D s u
ipra_subst shiftedData [MonicCoefficients.subst_shiftedData]

theorem shifted_hom (q p D S u s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := shiftedRelation q p D u
    Γ ⊢[PRAAx] coeffHom monicEvalBody q D R S q (two*D) r s (shiftedData q p D s u) :=
  MonicCoefficients.shifted_hom q p D S u s hq hD

theorem shifted_generator (q p D s u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    Γ ⊢[PRAAx] inst2 monicEvalBody (MonicBasis.basis q D one) (shiftedData q p D s u) ≐
      shiftedParameter q p D s u :=
  MonicCoefficients.shifted_generator q p D s u hq hD

theorem shifted_split_linear (q p D S u s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) :
    let R := weightedRoot q p u
    let r := shiftedRelation q p D u
    let x := shiftedData q p D s u
    let y := evenShiftData q D R S
    Γ ⊢[PRAAx] splitCoeffMap monicEvalBody evenRetraction q D R S (two*D) r s x y ⋏
      coeffLinear monicEvalBody evenRetraction q D R S (two*D) r s x y :=
  MonicCoefficients.shifted_split_linear q p D S u s hq hD

#print axioms shifted_hom
#print axioms shifted_generator
#print axioms shifted_split_linear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
