import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ExponentialScaleBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageCharge
import IPRADerivations.Algebra.FiniteSeries.ActiveGapCount
import IPRADerivations.Foundations.PowerCutoff

/-! # A finite positive-exponent cutoff for a prime stage

The quotient T supplies the far-power test for both strides without a
comparison between T and the table length. Its clipped value bounds
the number of active powers and is small enough to bound the offsets
after multiplying by p. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.PowerCutoff (prefix_le prefix_lt covers)
open LeanProofs.IPRA.Foundations.NaturalMinimum (minimum)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps active_count_cut)
open LiftSubst.Theta (CurveBranch)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem LiftSubst.Theta.CurveBranch.price_laws (s : CurveBranch) (p : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] s.denominator p*s.step ≐ two*s.rate p ⋏
      p*monus (s.scale p) one ≐ succ (s.rate p) ⋏
      le (two*succ (s.rate p)) (num 3*s.denominator p) := by
  have sc := s.scale_laws p hp
  exact .andI (s.ratio p hp).andE₂.andE₂.andE₁ (ExponentialScales.rate_bounds sc.andE₁ sc.andE₂)

namespace PrimeStage

variable (a : PrimeStage k)

def cutoff := Foundations.PowerCutoff.cutoff a.N a.p

/-- The number of positions budgeted for active powers. The final
position may already have reached the cutoff. -/
def activeCount := minimum (succ a.t) a.cutoff

theorem price_laws (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] a.branch.denominator a.p*a.branch.step ≐ two*a.branch.rate a.p ⋏
      a.p*monus (a.branch.scale a.p) one ≐ succ (a.branch.rate a.p) ⋏
      le (two*succ (a.branch.rate a.p)) (num 3*a.branch.denominator a.p) :=
  a.branch.price_laws a.p ok.andE₁

theorem cutoff_far (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] le a.N (pw a.p (succ (a.branch.step*a.cutoff))) :=
  covers a.N a.p a.branch.step ok.andE₁.andE₁ (a.branch.ratio a.p ok.andE₁).andE₁

theorem covers_active (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] le (Algebra.FiniteSeries.activeCount a.p a.N
      (positiveGaps a.branch.step (succ a.t)) (succ a.t)) a.activeCount :=
  active_count_cut a.p a.N a.branch.step (succ a.t) a.cutoff
    (le_trans Common.one_le_two ok.andE₁.andE₁) (a.cutoff_far ok)

theorem active_count_le (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] le (a.p*a.activeCount) (monus a.N one) :=
  prefix_le a.N a.p (succ a.t) (le_trans Common.one_le_two ok.andE₁.andE₁)

theorem active_count_lt (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] lt (a.p*a.activeCount) a.N := by
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,_,hx,hN,_⟩
  exact prefix_lt a.N a.p (succ a.t) (le_trans Common.one_le_two hp.andE₁) (le_trans hx hN)

theorem cutoff_zero (ok : Γ ⊢[PRAAx] a.valid) (small : Γ ⊢[PRAAx] le a.N a.p) :
    Γ ⊢[PRAAx] a.cutoff ≐ zero :=
  Foundations.PowerCutoff.cutoff_zero (le_trans Common.one_le_two ok.andE₁.andE₁) small

theorem counted_at_cutoff (cost w : PTm k) (ok : Γ ⊢[PRAAx] a.valid) :
    Γ ⊢[PRAAx] zle (a.countedLower a.cutoff a.collisions cost w) (a.lower cost w) :=
  a.counted_lower_le a.cutoff a.collisions cost w ok (a.cutoff_far ok) (le_refl _)

#print axioms CurveBranch.price_laws
#print axioms price_laws
#print axioms cutoff_far
#print axioms covers_active
#print axioms active_count_le
#print axioms active_count_lt
#print axioms cutoff_zero
#print axioms counted_at_cutoff

end PrimeStage
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
