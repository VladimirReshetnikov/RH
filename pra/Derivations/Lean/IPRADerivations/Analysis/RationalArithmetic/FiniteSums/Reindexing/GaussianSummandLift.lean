import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! # Passing a separate parameter to the index map of a sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftBody (t : PTm 2) : PTm 2 := inst2 t (var 0) (sndT (var 1))

theorem lift_at (t : PTm 2) (i g u : PTm n) :
    Γ ⊢[PRAAx] inst2 (liftBody t) i (pairT g u) ≐ inst2 t i u := by
  ipra_eval [liftBody]
  exact congrInst2 t (.eqRefl _) (snd_pair _ _)

#print axioms lift_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing
