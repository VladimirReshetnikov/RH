import IPRADerivations.Algebra.PolynomialWords.QuadraticCharacterRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageGuards

/-! # The quadratic polynomial at an active prime away from the twist -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 11500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_of_quadM_at_seven)
open TerminalGainCofinalSource (ready)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable (z : SourceData) {Γ : List (Fm PTm 1)} {c p : PTm 1}

theorem active_noRoot (rd : Γ ⊢[PRAAx] ready z c)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) z.modulus)
    (step : Γ ⊢[PRAAx] dvd z.modulus (two*(z.twist+one)))
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (ne : Γ ⊢[PRAAx] neg (p ≐ z.twist)) :
    Γ ⊢[PRAAx] noRoot p z.twist := by
  ipra_rcases z.active_prime_guards rd orig step active as ⟨hp,_,_,sides⟩
  have hd := rd.andE₁
  have hq := le_trans (Common.one_le_succ two) rd.andE₂.andE₂.andE₁
  have h16 := dvd_trans_all (dvd_of_multiple (d := num 16) (x := num 18480)
    (k := num 1155) (by ipra_ring)) orig
  have res := PrincipalLevelModulus.twist_residue _ _ hq h16 step
  ipra_cases sides as [same,inert] with [hp,hd,res,ne]
  · exact .botE _ (ne.impE same)
  exact noRoot_of_quadM_at_seven hp hd res inert.andE₁ inert.andE₂

#print axioms active_noRoot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
