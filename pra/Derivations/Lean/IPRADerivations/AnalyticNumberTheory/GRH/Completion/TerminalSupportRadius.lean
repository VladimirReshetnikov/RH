import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRestrictedMass
import IPRADerivations.Foundations.SquareRootNames
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1Algebra

/-! Read a rational complex coefficient with its own least
dyadic Euclidean radius. The result is zero on a zero input,
and exceeds any other valid radius by at most one mesh unit. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SquareRootNames (jn sqrt_cross sqrt_below)
open ComplexLogarithmRemainder (normSq)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared)
open RationalAlgebra (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def radius (v k : PTm n) :=
  jn (normSq (rawGaussian v)) (rawDen v*rawDen v) k

ipra_subst radius [jn,Search.mu]

theorem covers (v k : PTm n) :
    Γ ⊢[PRAAx] bounded v (radius v k) (unit k) := by
  have h := raw_den_positive (Γ := Γ) v
  exact bounded_of_cleared _ _ _ _ _ h (unit_positive k) (raw_represents v)
    (le_congr (mul_comm _ _) (.eqRefl _)
      (sqrt_cross (Common.pos_of_one_le (positive_product h h)) k))

theorem least (v k A : PTm n) (h : Γ ⊢[PRAAx] bounded v A (unit k)) :
    Γ ⊢[PRAAx] le (radius v k) A := by
  have cross := bounded_to_cleared _ _ _ _ _ (raw_den_positive v) (unit_positive k) (raw_represents v) h
  ipra_cases (lt_or_le A (radius v k)) as [low,ok] with [cross]
  · exact le_lt_absurd _ (le_congr (mul_comm _ _) (.eqRefl _) cross) (sqrt_below low)
  · exact ok

theorem rounded (v k A B : PTm n) (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded v A B) :
    Γ ⊢[PRAAx] le (radius v k*B) (A*unit k+B) := by
  let r := radius v k
  let d := rawDen v
  have pos := positive_product (raw_den_positive (Γ := Γ) v) (raw_den_positive v)
  have high := bounded_to_cleared _ _ _ _ _ (raw_den_positive v) hb (raw_represents v) h
  ipra_cases (zero_or_succ r) as [hz,hs] with [pos,high]
  · exact le_congr ((congrMul hz (.eqRefl B)).eqTrans (zero_mul B)).eqSymm (.eqRefl _) (zero_le _)
  · have small : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] lt (pred r) r := le_congr hs (.eqRefl _) (le_refl _)
    have low := le_of_lt (sqrt_below (u := normSq (rawGaussian v)) (v := d*d) (n := k) small)
    have sq : (r ≐ succ (pred r)) :: Γ ⊢[PRAAx] le ((d*d)*((pred r*B)*(pred r*B))) ((d*d)*((A*unit k)*(A*unit k))) := by
      have a := mul_le_mul_left (B*B) low
      have b := mul_le_mul_left (unit k*unit k) high
      exact le_trans (le_congr (by dsimp only [unit,d]; ipra_ring) (.eqRefl _) a)
        (le_congr (by dsimp only [unit,d]; ipra_ring) (by dsimp only [unit,d]; ipra_ring) b)
    have e := nat_sqrt_mono (RationalValueBounds.positive_cancel pos sq)
    have read := (congrMul hs (.eqRefl B)).eqTrans (succ_mul (pred r) B)
    exact le_congr read.eqSymm (.eqRefl _) (add_le_add_right B e)

#print axioms covers
#print axioms least
#print axioms rounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportRadius
