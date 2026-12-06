import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedComparison

/-! # The original auxiliary-form and index allowances

The rank fraction bounds the codimension of the short columns. At the
common positive scale, this pays the auxiliary completion charge.
The doubled index and the chain height allowance give the lower volume
row used by the original terminal comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLongFormBudget

open_ipra
open TerminalSignedComparison (lowerVolume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankFactor (N level : PTm n) : PTm n := two*(N*N)*level

def completionCost (N level levelNumerator r v : PTm n) : PTm n :=
  (rankFactor N level+one)*monus v r*levelNumerator

/-- The exact rank threshold from the original choice of translates
pays the full auxiliary completion allowance once cleared to the same
denominator as the level numerator. -/
theorem completion_budget (N level levelNumerator r v : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level*v) ((rankFactor N level+one)*r)) :
    Γ ⊢[PRAAx] le (completionCost N level levelNumerator r v) (v*levelNumerator) := by
  let K := rankFactor N level
  let missing := monus v r
  have split : Γ ⊢[PRAAx] v ≐ r+missing := eq_add_of_le hrv
  have expand := congrMul (.eqRefl K) split
  have reduced : Γ ⊢[PRAAx] le (K*(r+missing)) ((K+one)*r) :=
    le_congr expand (.eqRefl _) rank
  have narrow : Γ ⊢[PRAAx] le (K*missing) r := by ipra_le sl reduced
  have full : Γ ⊢[PRAAx] le ((K+one)*missing) (r+missing) := by ipra_le sl narrow
  exact mul_le_mul_right levelNumerator (le_congr (.eqRefl _) split.eqSymm full)

/-- The finite height inequality before its auxiliary completion, index,
and level allowances are charged. The positive and negative gain and
volume numerators have the same scale as the height and loss. -/
def heightBudget (N level levelNumerator r v H loss vp vm gp gm idx err : PTm n) : Fm PTm n :=
  le (v*H+two*r*gp+vm)
    (vp+two*idx+completionCost N level levelNumerator r v+v*(levelNumerator+loss)+two*r*gm+err)

/-- Clear the original long-form height inequality with the same rank
fraction as the final comparator. The three index units are doubled,
two level units are absorbed, and the chain contributes one loss unit. -/
theorem lower_volume_of_height_and_index (N level levelNumerator r v H loss vp vm gp gm idx err : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v)
    (rank : Γ ⊢[PRAAx] le (rankFactor N level*v) ((rankFactor N level+one)*r))
    (levelPay : Γ ⊢[PRAAx] le levelNumerator loss)
    (indexPay : Γ ⊢[PRAAx] le idx (num 3*v*loss))
    (height : Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err) :
    Γ ⊢[PRAAx] lowerVolume r v H loss vp vm gp gm err := by
  have complete := completion_budget N level levelNumerator r v hrv rank
  have scale := mul_le_mul_left v levelPay
  have index := mul_le_mul_left two indexPay
  unfold heightBudget at height
  unfold lowerVolume
  ipra_le sl height + sl complete + sl scale + sl scale + sl index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLongFormBudget
