import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCost
import IPRADerivations.Foundations.NaturalMinimum

/-! # Exact gain on one routed edge

The two endpoint tables have a common column offset `B` and a common
box offset `H`. A mark may remove some long columns from the price,
while the original site still contributes its full order `A` to
the determinant. Keep the resulting saving separately from the two
nonnegative corrections to the unshifted price. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.NaturalMinimum
  (minimum_removed scaled_minimum removed minimum_zero_left)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Long columns and `m` copies of the source weight, both charged
against the weight `V` at the routed partner. -/
def excess (q A W V m : PTm k) :=
  monus A (q*V) + m*monus W (q*V)

/-- Extra costs from the surviving long partner columns and from
the common offsets. `L` and `R` are singleton counts after marking. -/
def correction (q L R W V m B H : PTm k) :=
  minimum (monus L (q*V)) (q*(B+R)) +
    minimum (m*monus W (q*V)) (monus q one*H)

ipra_subst excess
ipra_subst correction

/-- `K` and `K'` list the two column families by height. Only the
partner column count needs to be expanded. -/
theorem deduction_gain_balance (q M M' K K' n A W V m B H : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (kept : Γ ⊢[PRAAx] le (singletons M K n) A)
    (partner : Γ ⊢[PRAAx] lowColumns K' n ≐ V+B)
    (sourceBoxes : Γ ⊢[PRAAx] lowBoxes K n ≐ m*W+H)
    (partnerBoxes : Γ ⊢[PRAAx] lowBoxes K' n ≐ m*V+H) :
    let L := singletons M K n
    let R := singletons M' K' n
    Γ ⊢[PRAAx] deduction q M M' K K' n + excess q A W V m + removed A L (q*V) ≐
      A + lowBoxes K n + lowColumns K n + correction q L R W V m B H := by
  intro L R
  have cap : Γ ⊢[PRAAx] q*(lowColumns K' n+R) ≐ q*V+q*(B+R) := by
    ipra_lc 𝔞 q * natEq partner
  unfold deduction excess correction
  ipra_rw [cap,sourceBoxes,partnerBoxes]
  ipra_lc natEq (minimum_removed A L (q*V) (q*(B+R)) kept) +
    natEq (scaled_minimum q m W V H hq)

/-- Both the gain and the correction vanish once the partner
covers the long order and the source weight. No cutoff on the
number of exponents used by the determinant is needed. -/
theorem covered_edge (q A L R W V m B H : PTm k)
    (kept : Γ ⊢[PRAAx] le L A) (long : Γ ⊢[PRAAx] le A (q*V))
    (short : Γ ⊢[PRAAx] le W (q*V)) :
    Γ ⊢[PRAAx] excess q A W V m ≐ zero ⋏ correction q L R W V m B H ≐ zero := by
  have live := le_trans kept long
  unfold excess correction
  unfold le at long live short
  refine .andI ?_ ?_
  · ipra_rw [long,short,mul_zero,add_zero]
  · ipra_rw* [live,short,mul_zero,minimum_zero_left,add_zero]

#print axioms deduction_gain_balance
#print axioms covered_edge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
