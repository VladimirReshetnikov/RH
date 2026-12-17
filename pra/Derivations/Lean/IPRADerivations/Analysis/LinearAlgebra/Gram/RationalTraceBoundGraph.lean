import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftLimit
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphVolume

/-! # Graph volume from a bounded kernel lift

The common clearing factor on the minor and the row index cancels
in the comparison. The graph can use any section satisfying the
bound, including one obtained after retracting a common subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift

open_ipra
open RationalGramFactors (subst_disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane (liftBound)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open private resize_columns from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceGraphVolume

variable {n : ℕ} {Γ : List (Fm PTm n)} {x : CutData n} {l : TraceLift n}
variable {τ i Z M S b c Q A H V L a d f : PTm n}

theorem scale_volume {D : PTm n} (hz : Γ ⊢[PRAAx] le one Z)
    (index : Γ ⊢[PRAAx] x.index ≐ Z*i)
    (minor : Γ ⊢[PRAAx] x.minor ≐ Z*M)
    (scale : Γ ⊢[PRAAx] pw l.scale two ≐ S)
    (hi : Γ ⊢[PRAAx] le one (τ*i))
    (bound : Γ ⊢[PRAAx] le (pw (τ*i) two*magnitude D) (pw M two*S*denominatorOf D)) :
    Γ ⊢[PRAAx] le (pw (τ*x.index) two*magnitude D) (pw (x.minor*l.scale) two*denominatorOf D) ⋏
      le one x.index := by
  refine .andI ?_ (le_congr (.eqRefl _) index.eqSymm
    (Common.one_le_mul _ _ hz (OrderTactics.one_le_of_mul_right hi)))
  ipra_rw [index,minor]
  ipra_rw [← scale] at bound
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (pw Z two) bound)

theorem graph_bound (e j : PTm n) (cols : Γ ⊢[PRAAx] b ≐ c)
    (fit : Γ ⊢[PRAAx] le l.m (two*x.rank*f))
    (il : Γ ⊢[PRAAx] integerRect L l.m d)
    (hz : Γ ⊢[PRAAx] le one Z)
    (index : Γ ⊢[PRAAx] x.index ≐ Z*i)
    (minor : Γ ⊢[PRAAx] x.minor ≐ Z*M)
    (scale : Γ ⊢[PRAAx] pw l.scale two ≐ S)
    (bound : Γ ⊢[PRAAx] liftBound Q A H V d a c (τ*i) (pw M two*S)) :
    let y := l.graph Q A V (matMul A V c d c) L a b e d j
    Γ ⊢[PRAAx] y.columns b ⋏ y.volume x H b τ f ⋏ le one x.index := by
  intro y
  dsimp only [liftBound] at bound
  ipra_rcases bound as ⟨iv,ker,inv,pos,_,limit⟩
  have both := scale_volume hz index minor scale pos limit
  have split := resize_columns (l := l) (D := A) e j cols il iv ker
  refine .andI split (.andI (.andI ?_ (.andI (y.column_bound b fit) ?_)) both.andE₂)
  · change Γ ⊢[PRAAx] matEq (matMul (ratInv y.F b) y.F b b b) (identityMat b) b b
    ipra_rw [cols] using [subst_matEq,subst_matMul,subst_ratInv,subst_identityMat]
    exact inv
  · ipra_rw [cols] using [subst_magnitude,subst_denominatorOf,subst_disc]
    exact both.andE₁

#print axioms scale_volume
#print axioms graph_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceLift
