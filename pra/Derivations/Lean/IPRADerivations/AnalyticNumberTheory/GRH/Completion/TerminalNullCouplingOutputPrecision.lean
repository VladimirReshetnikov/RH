import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingBoundSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRoom

/-! Bound both polynomials and provide the output precision with a linear increase in the input grid width. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sparse product and all substituted monomials fit under the same bound. -/
def outputBound (Q b m d : PTm n) :=
  let T := pw (succ d) (slotCount Q b) * d
  T + T * volume Q b m
ipra_subst outputBound [subst_slotCount,subst_volume]

def outputWidth (Q b m d K : PTm n) := K + succ (outputBound Q b m d)
ipra_subst outputWidth [subst_outputBound]

theorem output_room (Q b m d K : PTm n) :
    Γ ⊢[PRAAx] lt (outputBound Q b m d) (outputWidth Q b m d K) :=
  le_add_left _ _

theorem output_label (Q b m d K i : PTm n) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] lt i (outputWidth Q b m d K) :=
  lt_of_lt_of_le hi (le_add_right _ _)

/-- One extra place in the input grid exponent absorbs the factor d in the
precision required by the output comparison. -/
theorem output_precision (H D d W J : PTm n) (h : Γ ⊢[PRAAx] le (d + succ W) J) :
    Γ ⊢[PRAAx] le (VectorGrid.depth d W zero) (H + VectorGrid.depth (succ H + D) J zero) := by
  have hw := le_trans (le_add_left _ _) h
  have bound := pw_le_pw W (le_trans hw (le_succ_self J))
  have hd := le_trans (le_add_right _ _) (le_trans h (le_succ_self J))
  refine le_trans ?_ (le_trans (le_add_left _ D) (guard_room D H J))
  refine le_trans ?_ (pw_le_pw_exp (Common.one_le_succ J) hw)
  unfold VectorGrid.depth
  ipra_rw [monus_zero,pw_succ]
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (le_trans (mul_le_mul_right _ bound) (mul_le_mul_left _ hd))

#print axioms output_room
#print axioms output_label
#print axioms output_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
