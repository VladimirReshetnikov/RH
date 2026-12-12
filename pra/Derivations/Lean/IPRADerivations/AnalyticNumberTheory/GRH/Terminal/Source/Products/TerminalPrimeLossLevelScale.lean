import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeLossCharge
import IPRADerivations.Core.OrderTactics

/-! The exceptional level loss fits its single harmonic slot once
the selected level logarithm is at most twenty-five lift units. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossLevelScale

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalOriginalPrimeLoss (level denominator)
open TerminalOriginalPrimeLossCharge (unitCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the exceptional prime using the literal cleared logarithm
bound and the near rank bound (m^2le x). -/
theorem funded (N m f b x L F W V G : PTm n)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (logLevel : Γ ⊢[PRAAx] le (F*W) (num 25*m*L*G))
    (logFar : Γ ⊢[PRAAx] le G V)
    (logBase : Γ ⊢[PRAAx] le (num 50*F) L) :
    Γ ⊢[PRAAx] le (level N m f b F*W) (unitCharge f (x*b) L V*fact N) := by
  let H := fact N
  let A := num 4*H*f*b
  have upper := mul_le_mul_left (A*F*m) logLevel
  have low : Γ ⊢[PRAAx] le (num 100*F) (two*L) := by ipra_le! with [logBase]
  have log := LeanProofs.IPRA.Common.mul_le_mul low logFar
  have withRank := mul_le_mul_left (A*L*(num 25*F*G)) rank
  have withLog := mul_le_mul_left (A*L*x) log
  exact le_trans
    (le_congr (by dsimp [A,H,level,denominator]; ipra_ring) (by ipra_ring) upper)
    (le_trans withRank
      (le_congr (by ipra_ring) (by dsimp [A,H,unitCharge]; ipra_ring) withLog))

#print axioms funded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPrimeLossLevelScale
