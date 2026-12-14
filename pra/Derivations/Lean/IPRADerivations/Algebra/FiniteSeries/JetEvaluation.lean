import IPRADerivations.Algebra.FiniteSeries.TaylorEvaluation

/-! # Substitution of a finite jet into a univariate series

Read the coefficients through degree d. The output length N
is independent of the input length, so the argument may encode
a linear form in several variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def evalJet (q F R S d N Z A : PTm n) :=
  taylorAt jetEntry q F R S N (succ d) Z A
omit [Coefficients] in
ipra_subst evalJet [subst_taylorAt]

theorem eval_jet_congr (q F R S d N : PTm n) {Z Z' A A' : PTm n}
    (hZ : Γ ⊢[PRAAx] Z ≐ Z') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] evalJet q F R S d N Z A ≐ evalJet q F R S d N Z' A' := by
  ipra_rw [hZ,hA] using [subst_evalJet]

theorem eval_jet_sequence (f : PTm 2) (q F R S d N Z x : PTm n) :
    Γ ⊢[PRAAx] evalJet q F R S d N Z (sequence f (succ d) x) ≐
      taylorAt f q F R S N (succ d) Z x := by
  refine taylor_at_congr _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_sequence]
  exact (jet_entry _ _).eqTrans (sequence_decode _ hi)

#print axioms eval_jet_congr
#print axioms eval_jet_sequence

end LeanProofs.IPRA.Algebra.FiniteSeries
