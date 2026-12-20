import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadOriginalLevels
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedDimension

/-! Integer normalization of the two level losses. Scale the
original translates by A = 8 b². With projection coefficients
scaled by 2 b⁴ and character matrices divided by the dimension,
the symmetric trace costs 64 d at each prime. Reserve the same
amount for the residual at each prime, leaving A − 256 for the
identity Gram error. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale

open_ipra
open SpreadInducedRequest (levelCost)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (b : PTm n) := two*(b*b)*(b*b)

def halfError (b : PTm n) := monus (num 4*b*b) (num 128)

def discarded : PTm n := levelCost (num 64) (num 64) (num 32) (num 32)

theorem dimension_price (d : PTm n) :
    Γ ⊢[PRAAx] le ((num 16*d)*(two+two)) (d*num 64) := by ipra_le!

theorem principal_scale (d b : PTm n) :
    Γ ⊢[PRAAx] (num 16*d)*(coefficient b+coefficient b) ≐ d*(accuracy b*accuracy b) := by
  unfold coefficient accuracy
  ipra_ring

theorem reserve (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 6) b) :
    Γ ⊢[PRAAx] le one (halfError b) ⋏ halfError b+halfError b+discarded ≐ accuracy b := by
  have room : Γ ⊢[PRAAx] le (num 128) (num 4*b*b) := by
    ipra_le 4 * sl (Common.mul_le_mul hb hb) + 16
  have h : Γ ⊢[PRAAx] num 4*b*b ≐ num 128 + halfError b := eq_add_of_le room
  refine .andI ?_ ?_
  · have large := le_congr (.eqRefl _) h (show Γ ⊢[PRAAx] le (num 129) (num 4*b*b) by
      ipra_le 4 * sl (Common.mul_le_mul hb hb) + 15)
    ipra_le sl large
  · have twice : Γ ⊢[PRAAx] num 4*b*b+num 4*b*b ≐ accuracy b := by unfold accuracy; ipra_ring
    refine Prf.eqTrans ?_ ((congrAdd h h).eqSymm.eqTrans twice)
    unfold discarded levelCost
    ipra_ring

#print axioms principal_scale
#print axioms reserve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelScale
