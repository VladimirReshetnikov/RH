import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalLoss

/-! On the small nonsplit support compare the actual principal term with
the actual negative source entry. The residue condition suffices independently
of the number of lifts. -/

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

theorem absorb_at (z : SourceData) (p y c k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (chosen : Γ ⊢[PRAAx] smallNonsplit (scalarAt z.twist y) p (scalarAt z.far y) ≐ one)
    (budget : Γ ⊢[PRAAx] le
      (k*scalarAt z.lifts y*c*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y))
      (scalarAt z.placeCount y*(scalarAt z.baseLogNum y*scalarAt z.baseLogNum y)*
        liftMultiplier (scalarAt z.lifts y) p)) :
    Γ ⊢[PRAAx] le
      (k*(scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)))
      (inst2 z.signed.neg p y) := by
  have pos := le_trans Common.one_le_two hp
  have h := principal_cap_at z p y c hp hq read
  have gain := double_cap p (inst2 (principal z) p y)
    (fact (scalarAt z.far y)*c*(scalarAt z.near y*scalarAt z.base y))
    hp (le_congr (.eqRefl _) (by ipra_ring) h)
  exact loss_covers _ _ _ _ _ _ _ _ _ _ _ _ pos (le_congr (.eqRefl _) (by ipra_ring) gain)
    (small_loss z p y pos chosen) budget

theorem absorb_special_at (z : SourceData) (p y c t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (chosen : Γ ⊢[PRAAx] smallNonsplit (scalarAt z.twist y) p (scalarAt z.far y) ≐ one)
    (slots : Γ ⊢[PRAAx] le c (scalarAt z.placeCount y))
    (logs : Γ ⊢[PRAAx] le (t*scalarAt z.baseLogDen y) (scalarAt z.baseLogNum y))
    (special : Γ ⊢[PRAAx] (rem (pred p) (scalarAt z.lifts y) ≐ zero) ⋎
      (rem (succ p) (scalarAt z.lifts y) ≐ zero)) :
    Γ ⊢[PRAAx] le
      (t*t*(scalarAt z.lifts y*inst2 (principal z) p y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)))
      (inst2 z.signed.neg p y) :=
  absorb_at z p y c _ hp hq read chosen (special_budget _ _ _ _ _ _ _ special slots logs)

theorem absorb_special (z : SourceData) (p c : PTm 1) {Δ : List (Fm PTm 1)}
    (hp : Δ ⊢[PRAAx] le two p) (hq : Δ ⊢[PRAAx] le two z.modulus)
    (read : Δ ⊢[PRAAx] z.conductor ≐ c*z.modulus)
    (chosen : Δ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (slots : Δ ⊢[PRAAx] le c z.placeCount) (logs : Δ ⊢[PRAAx] le z.baseLogDen z.baseLogNum)
    (special : Δ ⊢[PRAAx] (rem (pred p) z.lifts ≐ zero) ⋎ (rem (succ p) z.lifts ≐ zero)) :
    Δ ⊢[PRAAx] le (z.lifts*inst2 (principal z) p (var 0)*(z.baseLogDen*z.baseLogDen))
      (inst2 z.signed.neg p (var 0)) := by
  have f := absorb_special_at (Γ := Δ) z p (var 0) c one hp
  simp only [at_variable] at f
  have h := f hq read chosen slots (le_congr (one_mul _).eqSymm (.eqRefl _) logs) special
  exact le_congr (by ipra_ring) (.eqRefl _) h

#print axioms absorb_at
#print axioms absorb_special_at
#print axioms absorb_special

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
