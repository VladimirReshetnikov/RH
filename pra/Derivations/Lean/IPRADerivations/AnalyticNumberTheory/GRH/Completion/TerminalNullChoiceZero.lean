import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.OppositePlaceWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeResidueLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceCost
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSelectedCount

/-! # The unscaled deduction at exponent zero

The source partner of a label `τ` at exponent zero is congruent
to `−τ` already at the base modulus. The list condition needed
for the minimum estimate is a consequence of source membership.
No distinctness or size condition on the labels is used here. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open ModularArithmetic.OppositeResidueLists (minusList opposite_labels)
open PowerResidue (gcd_one_left)
open PrimeRemainderPlaceWeights (placeWeight offWeight off_le opposite_minima zeroAllowance allowance_le)
open TerminalGainPartnerUnit (factor opposite)
open TerminalGainSelectedCount (members)
open TerminalOriginalPrimeGain (partner partnerAt selected)
open TerminalOriginalPrimeGainSum (classOneMask)

variable {k : ℕ} {Γ : List (Fm PTm k)}

theorem minus_of_members {q Q places : PTm k} (rows : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] minusList q places := by
  ipra_enter [hi]
  exact (rows.allOpen.wk.impE hi).andE₂.andE₂

theorem opposite_at_one (q Q j τ : PTm k)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd q Q) (hj : Γ ⊢[PRAAx] j ≐ one) :
    Γ ⊢[PRAAx] dvd q (τ+partnerAt Q j τ) := by
  have unit := (Gcd.congrGcd hj (.eqRefl Q)).eqTrans (gcd_one_left Q)
  have mul := dvd_mul_all τ (dvd_trans_all div (opposite Q j hQ unit))
  have eq : Γ ⊢[PRAAx] (j+factor Q j)*τ ≐ τ+τ*factor Q j := by
    ipra_lc 𝔞 τ*natEq hj
  exact (Division.rem_add_congr_all (.eqRefl (rem τ q))
    (rem_rem_of_dvd (x := τ*factor Q j) div)).eqTrans (dvd_congr eq mul)

theorem opposite_at_zero (q Q p e τ σ : PTm k)
    (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd q Q) (he : Γ ⊢[PRAAx] e ≐ zero)
    (route : Γ ⊢[PRAAx] σ ≐ partner Q p e τ) :
    Γ ⊢[PRAAx] dvd q (τ+σ) :=
  dvd_congr (congrAdd (.eqRefl _) route.eqSymm) (opposite_at_one q Q (pw p e) τ hQ div
    ((congrAp2 powF he (.eqRefl p)).eqTrans (pw_zero p)))

theorem zero_exclusions (q Q places p e τ σ : PTm k)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd q Q)
    (rows : Γ ⊢[PRAAx] members q Q places) (he : Γ ⊢[PRAAx] e ≐ zero)
    (route : Γ ⊢[PRAAx] σ ≐ partner Q p e τ) :
    Γ ⊢[PRAAx] ((classOneMask q τ ≐ zero) ⋏ selected places σ ≐ zero) ⋎
      ((classOneMask q σ ≐ zero) ⋏ selected places τ ≐ zero) :=
  opposite_labels hq (minus_of_members rows) (opposite_at_zero q Q p e τ σ hQ div he route)

/-- Upper bounds on the three reads of one marked column table. -/
def siteCaps (M K n τ q places x N b m B H : PTm k) : Fm PTm k :=
  let W := placeWeight (selected places τ) x N b
  le (singletons M K n) (classOneMask q τ*(x*b)) ⋏
    le (lowColumns K n) (W+B) ⋏ le (lowBoxes K n) (m*W+H)

ipra_subst siteCaps {v} [TerminalOriginalPrimeGainSum.subst_classOneMask,
  TerminalOriginalPrimeGainSum.subst_selected,PrimeRemainderPlaceWeights.subst_placeWeight]

theorem zero_deduction {M M' K K' n τ σ q places x N b m B H : PTm k}
    (small : Γ ⊢[PRAAx] le (offWeight x N b) b)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (rows : Γ ⊢[PRAAx] minusList q places)
    (opp : Γ ⊢[PRAAx] dvd q (τ+σ))
    (first : Γ ⊢[PRAAx] siteCaps M K n τ q places x N b m B H)
    (last : Γ ⊢[PRAAx] siteCaps M' K' n σ q places x N b m B H) :
    Γ ⊢[PRAAx] le (deduction one M M' K K' n) (zeroAllowance x N b m B H) :=
  opposite_minima _ _ _ _ _ _ (classOneMask q τ) (classOneMask q σ)
    (selected places τ) (selected places σ) x N b m B H small (opposite_labels hq rows opp)
    first.andE₁ last.andE₁ first.andE₂.andE₁ last.andE₂.andE₁ first.andE₂.andE₂ last.andE₂.andE₂

/-- The original uniform estimate, using the literal partner at exponent zero. -/
theorem zero_price {M M' K K' n τ σ q Q places x N b m B H : PTm k} (p e : PTm k)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd q Q)
    (rows : Γ ⊢[PRAAx] members q Q places) (he : Γ ⊢[PRAAx] e ≐ zero)
    (route : Γ ⊢[PRAAx] σ ≐ partner Q p e τ)
    (hx : Γ ⊢[PRAAx] le one x) (hn : Γ ⊢[PRAAx] le x N)
    (first : Γ ⊢[PRAAx] siteCaps M K n τ q places x N b m B H)
    (last : Γ ⊢[PRAAx] siteCaps M' K' n σ q places x N b m B H) :
    Γ ⊢[PRAAx] le (deduction one M M' K K' n) (two*(b+B)+m*offWeight x N b+H) := by
  have small := off_le b hx hn
  exact le_trans (zero_deduction small hq (minus_of_members rows)
      (opposite_at_zero q Q p e τ σ hQ div he route) first last)
    (allowance_le _ _ _ _ _ _ small)

#print axioms zero_exclusions
#print axioms zero_deduction
#print axioms zero_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
