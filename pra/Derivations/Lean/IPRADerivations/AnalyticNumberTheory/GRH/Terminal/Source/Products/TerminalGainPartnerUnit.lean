import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives
import IPRADerivations.DiophantineNumberTheory.GcdNormalize

/-! The literal source partner is multiplication by a unit, with
the same identity fallback as the original place action. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerUnit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (gcd_rem)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (gcd_reflect)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (gcd_one_left)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self' gcd_greatest' eq_one_of_dvd_one)
open LeanProofs.IPRA.DiophantineNumberTheory.GcdNormalize (congrGcd)
open TerminalOriginalPrimeGain (partnerAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (Q j : PTm n) :=
  let unit := eqb (gcd j Q) one
  unit*monus Q (rem j Q)+monus one unit

theorem partner_readback (Q j τ : PTm n) : partnerAt Q j τ = rem (τ*factor Q j) Q := rfl

theorem factor_at_unit (Q j : PTm n) (unit : Γ ⊢[PRAAx] gcd j Q ≐ one) :
    Γ ⊢[PRAAx] factor Q j ≐ monus Q (rem j Q) := by
  dsimp only [factor]
  ipra_rw [eqb_of_eq unit,monus_self]
  ipra_ring

theorem factor_at_nonunit (Q j : PTm n) (nonunit : Γ ⊢[PRAAx] neg (gcd j Q ≐ one)) :
    Γ ⊢[PRAAx] factor Q j ≐ one := by
  dsimp only [factor]
  ipra_rw [eqb_of_ne nonunit,monus_zero]
  ipra_ring

/-- Both branches of the source partner action are permutations of
the residue representatives and preserve the unit mask. -/
theorem factor_unit (Q j : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] gcd (factor Q j) Q ≐ one := by
  refine .orE (eq_or_ne (gcd j Q) one) ?_ ?_
  · ipra_branch unit with [hQ]
    have positive := Common.pos_of_two_le hQ
    have rPositive : (gcd j Q ≐ one)::Γ ⊢[PRAAx] rem j Q ≐ succ (pred (rem j Q)) := by
      refine .orE (zero_or_succ (rem j Q)) ?_ Prf.hyp0
      ipra_branch zeroR with [positive,unit,hQ]
      have divides := gcd_greatest' positive zeroR (dvd_self' positive)
      have self := eq_one_of_dvd_one positive (dvd_congr unit divides)
      exact le_lt_absurd _ (le_congr (.eqRefl two) self hQ) (le_refl two)
    have hr := (div_mod_at (x := j) positive).andE₂
    exact (congrGcd (factor_at_unit Q j unit) (.eqRefl Q)).eqTrans
      ((gcd_reflect rPositive hr).eqTrans ((gcd_rem positive j).eqTrans unit))
  · ipra_branch nonunit
    exact (congrGcd (factor_at_nonunit Q j nonunit) (.eqRefl Q)).eqTrans (gcd_one_left Q)

/-- At a unit prime power, the literal multiplier is its negative
residue. -/
theorem opposite (Q j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (unit : Γ ⊢[PRAAx] gcd j Q ≐ one) : Γ ⊢[PRAAx] dvd Q (j+factor Q j) := by
  have positive := Common.pos_of_one_le hQ
  let r := rem j Q
  let m := monus Q r
  let k := quo j Q
  have div := div_mod_at (x := j) positive
  have split : Γ ⊢[PRAAx] r+m ≐ Q := (eq_add_of_le (le_of_lt div.andE₂)).eqSymm
  have whole := congrAdd div.andE₁ (factor_at_unit Q j unit)
  have rearrange : Γ ⊢[PRAAx] (Q*k+r)+m ≐ Q*k+(r+m) := add_assoc (Q*k) r m
  refine dvd_of_eq' positive (w := succ k) (whole.eqTrans (rearrange.eqTrans ?_))
  exact (congrAdd (.eqRefl _) split).eqTrans (by ipra_ring)

#print axioms factor_unit
#print axioms opposite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPartnerUnit
