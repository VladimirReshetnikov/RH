import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalLocal

/-! Two consecutive multiplicities cost at most two, including at the
ramified prime. A weighted quotient telescope retains this parity saving
at every digit, even for a nonstandard number of digits. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLocalPrimeGain (multiplicity row)
open LeanProofs.IPRA.Combinatorics.LegendreDigits (digit_step)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjacent (d p e : PTm n) :
    Γ ⊢[PRAAx] le (multiplicity d p e+multiplicity d p (succ e)) two := by
  ipra_cases (eq_or_ne p d) as [ram,inert]
  · simp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [eqb_of_eq ram,monus_self]
    ipra_le! with [Common.sg_le_one e,Common.sg_le_one (succ e)]
  ipra_cases (par_cases e) as [even,odd] with [inert]
  · have h := multiplicity_cap (Γ := (par e ≐ zero) :: neg (p ≐ d) :: Γ) d p (succ e)
    have off : (par e ≐ zero) :: neg (p ≐ d) :: Γ ⊢[PRAAx] multiplicity d p e ≐ zero := by
      dsimp only [TerminalLocalPrimeGain.multiplicity]
      ipra_rw [eqb_of_ne inert,even]
      ipra_ring
    ipra_rw [off,zero_add]
    exact h
  have off : (par e ≐ one) :: neg (p ≐ d) :: Γ ⊢[PRAAx] multiplicity d p (succ e) ≐ zero := by
    dsimp only [TerminalLocalPrimeGain.multiplicity]
    ipra_rw [eqb_of_ne inert,par_succ,odd,monus_self]
    ipra_ring
  ipra_rw [off,add_zero]
  exact multiplicity_cap _ _ _

def parityBudget (d p e F : PTm n) :=
  (two+monus p one*multiplicity d p (succ e))*quo F (pw p e)

theorem parity_step (d p e F : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le
      (monus p one*(p+one)*multiplicity d p (succ e)*quo F (pw p (succ e))+
        parityBudget d p (succ e) F) (parityBudget d p e F) := by
  have split := eq_add_of_le (le_trans Common.one_le_two hp)
  have next := digit_step (ValuationMul.p_pos hp) F e
  have digit := le_congr (.eqRefl _) next.eqSymm (le_add_right _ _)
  have pair := adjacent (Γ := Γ) d p (succ e)
  unfold parityBudget
  ipra_le 𝔞 (two+monus p one*multiplicity d p (succ e))*sl digit +
    𝔞 (monus p one*quo F (pw p (succ e)))*sl pair with
    𝔞 (two*quo F (pw p (succ e)))*natEq split

theorem adjacent_row (d p e Y W F : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le
      (monus p one*(p+one)*row d p (succ e) Y W F + Y*parityBudget d p (succ e) F)
      (Y*parityBudget d p e F) := by
  have h := parity_step d p e F hp
  have cap := Common.monus_le_self (Γ := Γ) (quo F (pw p (succ e))*Y) (F*W)
  unfold TerminalLocalPrimeGain.row TerminalLocalPrimeGain.positivePart
  ipra_le 𝔞 Y*sl h + 𝔞 (monus p one*(p+one)*multiplicity d p (succ e))*sl cap

#print axioms adjacent
#print axioms parity_step
#print axioms adjacent_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
