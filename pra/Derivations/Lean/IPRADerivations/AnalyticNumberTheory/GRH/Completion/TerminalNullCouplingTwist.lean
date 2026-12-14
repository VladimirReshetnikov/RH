import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRootOrder

/-! A single twist of order D−1 clears the rounding error for every length. The remaining exponent is below D. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDescentClockArithmetic (ceiling ceiling_lower ceiling_least subst_ceiling)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Shift all the cleared coefficients by the same power of the local
parameter. Its order is strictly below that of p, even for D = 1. -/
def twistHeight (D : PTm n) := monus D one
ipra_subst twistHeight

/-- Number of remaining powers of the local parameter after removing
the rounded power of p from a twisted numerator. -/
def tailHeight (p D d L : PTm n) :=
  monus (twistHeight D + rootHeight p D d L) (D*rootOrder p D d L)
ipra_subst tailHeight [subst_twistHeight,subst_rootHeight,subst_rootOrder]

theorem twist_lt (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (twistHeight D) D := by
  unfold twistHeight
  exact le_congr (by ipra_ring) (eq_add_of_le hD).eqSymm (le_refl (one + monus D one))

theorem twist_split (p D d L : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] twistHeight D + rootHeight p D d L ≐
      D*rootOrder p D d L + tailHeight p D d L := by
  refine eq_add_of_le ?_
  have h := root_order_strict p D d L hD
  unfold twistHeight
  ipra_le sl h with -natEq (eq_add_of_le hD)

theorem tail_lt (p D d L : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] lt (tailHeight p D d L) D := by
  have e := twist_split p D d L hD
  have hi := twist_lt D hD
  have lo := ceiling_lower (rootHeight p D d L) D hD
  unfold rootOrder at e
  ipra_le sl hi + sl lo with natEq e

#print axioms twist_lt
#print axioms twist_split
#print axioms tail_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
