import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaHalf

/-! Halving a finite series in the packed monic residue algebra.
The entrywise identity applies to every table, including an empty truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open ModularArithmetic (halfUnit subst_halfUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_add_halves (q F N A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    let H := jetScale q F N (halfUnit q) A
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ jetAdd q F N (jetZero q F N) A := by
  intro H
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hq,odd] using [H,subst_jetAddData,subst_jetScale,subst_halfUnit,subst_jetZero]
  ipra_scope i sh Δ shifting [q,F,N,A]
  have scale := jet_scale_at q' F' N' (halfUnit q') A' i hi
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  refine (sum_congr _ _ scale scale).eqTrans ((add_halves _ _ _ hq odd).eqTrans ?_)
  exact (one_vec _ _ _).eqTrans (sum_congr _ _ (jet_zero_at _ _ _ _ hi).eqSymm (.eqRefl _))

/-- The unit law reduces even the zeroth power, so every power is recovered exactly. -/
theorem jet_add_halves_power (q F R S N A i : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let Y := jetPower q F R S N A i
    let H := jetScale q F N (halfUnit q) Y
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ Y := by
  have pos := le_trans Common.one_le_two hq
  have e := jet_power_unit q F R S N A i hq hF hR
  exact (jet_add_halves _ _ _ _ pos odd).eqTrans
    ((jet_add_congr _ _ _ (.eqRefl _) e.eqSymm).eqTrans ((jet_zero_add_mul _ _ _ _ _ _ _ pos).eqTrans e))

theorem jet_add_halves_sum (f : PTm 2) (q F N t x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    let Y := jetSum f q F N t x
    let H := jetScale q F N (halfUnit q) Y
    Γ ⊢[PRAAx] jetAdd q F N H H ≐ Y :=
  (jet_add_halves _ _ _ _ hq odd).eqTrans
    ((jet_add_comm _ _ _ _ _).eqTrans (jet_add_zero_sum _ _ _ _ _ _ hq))

#print axioms jet_add_halves
#print axioms jet_add_halves_power
#print axioms jet_add_halves_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
