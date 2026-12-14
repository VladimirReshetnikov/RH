import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightShift

/-! Raise the clearing degree of a single exponential term.

When j pays for the denominator at order m, passing from j to d
multiplies the entire term by a single scalar at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_weight_shift (p k F d N A j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    let q := pw p k
    Γ ⊢[PRAAx] jetScale q F N (weight p k d m) A ≐
      jetScale q F N (pw p (monus d j)) (jetScale q F N (weight p k j m) A) := by
  have e := weight_shift p k d j m hp hj hm
  apply sequence_congr_bounded jetScaleBody jetScaleBody
  ipra_enter [hi] with [hq,e] using [subst_jetScaleData,subst_jetScale,subst_weight,pw,rem]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  refine (scalar_residue_congr _ _ _ _ _ hq e).eqTrans ?_
  exact (Coefficients.scale_mul _ _ _ _ _ hq).eqSymm.eqTrans
    (scalar_right_congr _ _ _ (jet_scale_at _ _ _ _ _ _ hi).eqSymm)

theorem jet_main_shift (p k F R S X d N A j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N A m ≐
      jetScale (pw p k) F N (pw p (monus d j)) (jetMainTerm p k F R S X j N A m) :=
  jet_weight_shift _ _ _ _ _ _ _ _ hp hq hj hm

#print axioms jet_weight_shift
#print axioms jet_main_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
