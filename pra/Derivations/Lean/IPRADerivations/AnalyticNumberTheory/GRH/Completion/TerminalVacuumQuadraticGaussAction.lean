import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussInput
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedTwoSidedAction

/-! # The quadratic Gauss shell under a scaled two-sided action

Each primitive phase has its own scaling, left matrix and transposed
right matrix. The escape estimate for the untransformed input and
the three families of inverse bounds suffice for the entire shell. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussAction

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size word)
open GaussianEnergyShell (vector threshold)
open GaussianNamedAxisOperator (Op)
open GaussianNamedAxisAction (address)
open GaussianNamedTwoSidedAction (valid output subst_output earlier_cut apply_vector)
open TerminalVacuumQuadraticGaussGrid (observations readAt)
open TerminalVacuumQuadraticGaussInput (input subst_input factor factor_positive subst_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameF (s l q : Op) := GaussianNamedTwoSidedAction.nameF s l q observations readAt

def datum (R C P d y r w : PTm n) :=
  output R C (phi P) (input (R*C) P d r w) y

def limit (s l q : Op) (R C P d z : PTm n) :=
  two*GaussianNamedTwoSidedAction.factor s l q R C (phi P) z (factor (R*C) P d)

ipra_subst datum [subst_output,subst_input,phi,subst_ap2]
ipra_subst limit [GaussianNamedTwoSidedAction.subst_factor,subst_factor,phi,subst_ap2,two]

theorem limit_positive (s l q : Op) (R C P d z : PTm n) :
    Γ ⊢[PRAAx] le one (limit s l q R C P d z) :=
  Common.one_le_two_mul _ (GaussianNamedTwoSidedAction.factor_positive s l q R C (phi P) z _
    (factor_positive (R*C) P d))

theorem shell_vector (E : PTm 3) (s l q : Op) (R C P d y z r p t base : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (ok : Γ ⊢[PRAAx] valid s l q R C (phi P) y z)
    (cut : Γ ⊢[PRAAx] le (threshold (GaussianOrderedTimeShell.rank base)
      (limit s l q R C P d z)) (fstT base))
    (ht : Γ ⊢[PRAAx] lt t (size E (R*C*phi P) r p)) :
    Γ ⊢[PRAAx] vector (nameF s l q) address (R*C*phi P)
      (datum R C P d y r (word E (R*C*phi P) r p t)) r base (limit s l q R C P d z) := by
  have early := le_trans (earlier_cut s l q R C (phi P) z (factor (R*C) P d)
    (GaussianOrderedTimeShell.rank base)) cut
  have src := TerminalVacuumQuadraticGaussInput.shell_vector E (R*C) P d r p t base hP hd class7 early ht
  exact apply_vector s l q observations readAt R C (phi P) _ y z r (factor (R*C) P d)
    (GaussianOrderedTimeShell.rank base) base (phi_positive hP) ok (factor_positive (R*C) P d) cut src

#print axioms limit_positive
#print axioms shell_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussAction
