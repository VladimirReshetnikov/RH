import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLoss
import IPRADerivations.Core.BinderTactics

/-! Read the multiplier in the original ordinary local loss at a
prime congruent to (+1) or (-1) modulo the number of lifts. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossMultiplier

open_ipra
open LeanProofs.IPRA.Common (sg_of_one_le)
open LeanProofs.IPRA.Signum (sg sg_zero)
open TerminalOriginalPrimeLoss (liftMultiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem active (m p : PTm n)
    (h : Γ ⊢[PRAAx] le one (eqb (rem (pred p) m) zero+eqb (rem (succ p) m) zero)) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ m := by
  dsimp only [liftMultiplier]
  ipra_rw [sg_of_one_le h,monus_self]
  ipra_ring

theorem plus (m p : PTm n) (h : Γ ⊢[PRAAx] dvd m (succ p)) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ m :=
  active m p (le_congr (eqb_of_eq h) (.eqRefl _) (le_add_left _ _))

theorem minus (m p : PTm n) (h : Γ ⊢[PRAAx] dvd m (pred p)) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ m :=
  active m p (le_congr (eqb_of_eq h) (.eqRefl _) (le_add_right _ _))

theorem other (m p : PTm n)
    (hm : Γ ⊢[PRAAx] neg (dvd m (pred p))) (hp : Γ ⊢[PRAAx] neg (dvd m (succ p))) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ one := by
  dsimp only [liftMultiplier]
  ipra_rw [eqb_of_ne hm,eqb_of_ne hp,zero_add,sg_zero,monus_zero]
  ipra_ring

#print axioms plus
#print axioms minus
#print axioms other

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossMultiplier
