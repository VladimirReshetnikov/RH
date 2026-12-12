import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeExponent

/-! The rounded original valuation has finite support at the far
cutoff and one exceptional level prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeExponentSupport

open_ipra
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainRounding (floor subst_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rounded_zero (a : ZB) (D : PTm 2) (i y : PTm n)
    (hp : Γ ⊢[PRAAx] inst2 a.pos i y ≐ zero) (hn : Γ ⊢[PRAAx] inst2 a.neg i y ≐ zero) :
    Γ ⊢[PRAAx] inst2 (TerminalGainFold.rounded a D).pos i y ≐ zero ⋏
      inst2 (TerminalGainFold.rounded a D).neg i y ≐ zero := by
  have read : (TerminalGainFold.rounded a D).val i y = floor (a.val i y) (inst2 D i y) :=
    subst_floor ![i,y] ⟨a.pos,a.neg⟩ D
  change Γ ⊢[PRAAx] ((TerminalGainFold.rounded a D).val i y).pos ≐ zero ⋏
    ((TerminalGainFold.rounded a D).val i y).neg ≐ zero
  rw [read]
  let d := inst2 D i y
  let p := inst2 a.pos i y
  let m := inst2 a.neg i y
  change Γ ⊢[PRAAx] quo (p+monus (m*d) m) d ≐ zero ⋏ m ≐ zero
  have z := congrAdd hp (congrMonus (congrMul hn (.eqRefl d)) hn)
  have eq : Γ ⊢[PRAAx] zero+monus (zero*d) zero ≐ zero := by
    ipra_rw [zero_mul,monus_self]
    ipra_ring
  exact .andI ((congrAp2 quoF (z.eqTrans eq) (.eqRefl d)).eqTrans (quo_zero d)) hn

/-- The original positive numerator vanishes from the far cutoff onward. -/
theorem positive_zero_after_far (s : SourceData) (i y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (large : Γ ⊢[PRAAx] le (scalarAt s.far y) i) :
    Γ ⊢[PRAAx] inst2 s.signed.pos i y ≐ zero := by
  have hp := le_trans hx (le_trans hN large)
  have gain := TerminalOriginalPrimeGainSum.zero_after_far (scalarAt s.twist y) i (scalarAt s.modulus y)
    (scalarAt s.conductor y) (scalarAt s.places y) (scalarAt s.near y) (scalarAt s.far y)
    (scalarAt s.base y) (scalarAt s.lifts y) (scalarAt s.rank y) hQ hp hx hN hb div large
  rw [s.gain_at]
  exact (congrMul gain (.eqRefl _)).eqTrans (zero_mul _)

/-- The actual rounded signed gain vanishes except below the far
cutoff and at the selected level prime. Both natural halves vanish. -/
theorem zero_after_far (s : SourceData) (i y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (large : Γ ⊢[PRAAx] le (scalarAt s.far y) i)
    (other : Γ ⊢[PRAAx] neg (i ≐ scalarAt s.exceptionPrime y)) :
    Γ ⊢[PRAAx] inst2 s.rounded.pos i y ≐ zero ⋏ inst2 s.rounded.neg i y ≐ zero := by
  have loss := TerminalOriginalPrimeLoss.beyond_cutoff (scalarAt s.twist y) i (scalarAt s.far y)
    (scalarAt s.exceptionPrime y) (scalarAt s.lifts y) (scalarAt s.placeCount y)
    (scalarAt s.near y*scalarAt s.base y) (scalarAt s.base y)
    (scalarAt s.baseLogNum y) (scalarAt s.baseLogDen y) large other
  apply rounded_zero
  · exact positive_zero_after_far s i y hQ hx hN hb div large
  · rwa [s.loss_at]

#print axioms zero_after_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeExponentSupport
