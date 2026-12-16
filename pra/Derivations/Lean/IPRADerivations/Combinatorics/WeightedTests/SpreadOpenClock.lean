import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenDenominator
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenTail
import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Cubic decay pays for the frame denominator, degree and unipotent order -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (lifts unipotent wide)
open SpreadLinkConditions (tests)
open SpreadLinkFilling (bessel)
open SpreadNeighborRankWeights.Program (factorials numerator payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b q r k f ρ N w u H P Q B d C : PTm n}

private theorem exponent (f : PTm n) (width : Γ ⊢[PRAAx] wide k (lifts ρ)) :
    Γ ⊢[PRAAx] le (two*(k+(two*ρ+one))*f*(two*ρ+one) +
      (f*(lifts ρ*(k+lifts ρ))+f*(k+lifts ρ)) + num 23*(f*(ρ*(two*k+two*ρ+one))))
      (pw k (num 3)*f) := by
  unfold wide lifts at width
  have hm : Γ ⊢[PRAAx] le (two*ρ+two) k := by ipra_le! with [width]
  have hk : Γ ⊢[PRAAx] le (num 80) k := by ipra_le! with [width]
  have cube : Γ ⊢[PRAAx] pw k (num 3) ≐ k*k*k := by ipra_pow_eq
  unfold lifts
  ipra_rw [cube]
  ipra_le! with [hm,hk]

theorem clock (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (size : Γ ⊢[PRAAx] le (k+(two*ρ+one)) b) :
    Γ ⊢[PRAAx] le (divisor P Q b w H u k f ρ*unipotent (q*r) f ρ k)
      (numProd P Q b k f ρ*decay b k f) := by
  unfold tests at arith
  ipra_rcases arith as ⟨range,_,_,cap,wt,hk,hw,wb,hu,small⟩
  have guards := SpreadLinkFilling.guards _ _ _ _ _ _ _ range
  have hb : Γ ⊢[PRAAx] le one b := le_trans hw wb
  have h2 : Γ ⊢[PRAAx] le two b := le_trans (by ipra_le!) guards.andE₁
  have price := SpreadBesselDegree.upper k (lifts ρ) b w H u f hk hw wb hu small
  have degree := le_trans price (Common.mul_le_mul
    (pw_le_pw _ (le_congr (.eqRefl _) (Common.mul_one_right _) wt))
    (pw_le_pw _ h2))
  have vol := denProd_le (f := f) hb cap size
  have order := pw_le_pw (f*(ρ*(two*k+two*ρ+one))) guards.andE₂.andE₂.andE₂.andE₁
  unfold divisor numerator unipotent decay
  refine le_trans (Common.mul_le_mul (Common.mul_le_mul vol degree) order) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (numProd P Q b k f ρ)
    (pw_le_pw_exp hb (exponent f range.andE₂.andE₂.andE₁)))

#print axioms clock

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
