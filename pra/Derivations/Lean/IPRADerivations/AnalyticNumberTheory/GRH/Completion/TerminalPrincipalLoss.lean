import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalPlaces

/-! Exact comparison with the cleared loss. At residues ±1 the multiplier
pays for every lift. The logarithm and fibre factors can then be used
for a quantitative margin. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at small_zero_at_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem special_lifts (m p : PTm n)
    (special : Γ ⊢[PRAAx] (rem (pred p) m ≐ zero) ⋎ (rem (succ p) m ≐ zero)) :
    Γ ⊢[PRAAx] liftMultiplier m p ≐ m := by
  have pos : Γ ⊢[PRAAx] le one
      (eqb (rem (pred p) m) zero+eqb (rem (succ p) m) zero) := by
    ipra_cases special as [lo,hi]
    · exact le_congr (eqb_of_eq lo) (.eqRefl _) (le_add_right _ _)
    · exact le_congr (eqb_of_eq hi) (.eqRefl _) (le_add_left _ _)
  dsimp only [liftMultiplier]
  ipra_rw [Common.sg_of_one_le pos,monus_self]
  ipra_ring

theorem small_loss (z : SourceData) (p y : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (chosen : Γ ⊢[PRAAx] smallNonsplit (scalarAt z.twist y) p (scalarAt z.far y) ≐ one) :
    Γ ⊢[PRAAx] p*inst2 z.signed.neg p y ≐
      num 4*fact (scalarAt z.far y)*scalarAt z.placeCount y*
        (scalarAt z.near y*scalarAt z.base y)*(scalarAt z.baseLogNum y*scalarAt z.baseLogNum y)*
        liftMultiplier (scalarAt z.lifts y) p := by
  have low : Γ ⊢[PRAAx] le p (scalarAt z.far y) := by
    ipra_cases (lt_or_le p (scalarAt z.far y)) as [below,late] with [chosen]
    · exact le_of_lt below
    have off := small_zero_at_cutoff (scalarAt z.twist y) p (scalarAt z.far y) late
    exact le_lt_absurd _ (le_congr chosen off (le_refl _)) (le_refl one)
  rw [z.loss_at]
  exact ordinary_at _ _ _ _ _ _ _ _ _ _ hp low chosen

theorem loss_covers (p F a c m Z X f L b Y k : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (gain : Γ ⊢[PRAAx] le (p*X) (num 4*F*c*a))
    (loss : Γ ⊢[PRAAx] p*Y ≐ num 4*F*f*a*(L*L)*b)
    (budget : Γ ⊢[PRAAx] le (k*m*c*(Z*Z)) (f*(L*L)*b)) :
    Γ ⊢[PRAAx] le (k*(m*X*(Z*Z))) Y := by
  apply Common.mul_cancel_le hp
  ipra_le 𝔞 (k*m*(Z*Z))*sl gain + 𝔞 (num 4*F*a)*sl budget with natEq loss

theorem special_budget (p m c f Z L t : PTm n)
    (special : Γ ⊢[PRAAx] (rem (pred p) m ≐ zero) ⋎ (rem (succ p) m ≐ zero))
    (slots : Γ ⊢[PRAAx] le c f) (logs : Γ ⊢[PRAAx] le (t*Z) L) :
    Γ ⊢[PRAAx] le (t*t*m*c*(Z*Z)) (f*(L*L)*liftMultiplier m p) := by
  ipra_rw [special_lifts m p special]
  ipra_le 𝔞 (m*((t*Z)*(t*Z)))*sl slots + 𝔞 (f*m)*sl (Common.mul_le_mul logs logs)

#print axioms special_lifts
#print axioms small_loss
#print axioms loss_covers
#print axioms special_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
