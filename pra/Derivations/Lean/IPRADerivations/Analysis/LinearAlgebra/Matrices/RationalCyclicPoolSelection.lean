import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyIndependentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSingleOrbitSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyPoolSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicLoss

/-! # Greedy selection on the product of cyclic differences

Use the orthogonal source projection only for the retained energy
estimate. The selector sees P A applied to the actual difference
columns. The group input for the second moment is one orbit sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalIndependentColumns (selectedRank selectedProjector selected_projector fixes_selected)
open RationalOrthogonalBasis (absorbCols_kernel_complement absorbGain_le_cols positivePivots_zero)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMetricTraceInequalities (orthProjector)
open RationalMatrixTraceAndProjectors (matTrace)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIndependentColumns (pool_selection translated_basis_with isometries)
open RationalProjectedEnergy (gramOp nearIdentity retainedEnergy singleBound second_of_single
  leftAction preserves projected_inside)
open RationalDivision (rationalEq_of_eq)
open RootFreeGreedyRank (greedyStepCount199 logEnough199)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody greedyBasis greedyRank)
open RationalMatrixTraceAndProjectors (metricGram)

theorem cyclic_pool_selection (U p q : PTm 2) (G H P A T N m s v b K y w i f l d : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (action : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s i f)
    (trace : Γ ⊢[PRAAx] traceBound T s i f s)
    (hi : Γ ⊢[PRAAx] le one i) (room : Γ ⊢[PRAAx] le (pw b (num 8)*f) i)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] le one (retained H T s f))
    (kpos : Γ ⊢[PRAAx] le one K) (kbound : Γ ⊢[PRAAx] le K (pw b two))
    (hd : Γ ⊢[PRAAx] le one d)
    (rate : Γ ⊢[PRAAx] le (num 199 * retained H T s f) (num 200 * v))
    (log : Γ ⊢[PRAAx] logEnough199 K l d)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : let Q := sourceProjection H T s f
      Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s (retained H T s f) b)
    (second : Γ ⊢[PRAAx] singleBound U G H A N m s v b y) :
    let Y := candidates P A T m s f
    let z := greedy199Param G zero Y m s y
    let a := retained H T s f
    let j := greedyStepCount199 v a l d
    let r := greedyRank (translateBlockBody U) G N m s z j
    let B := greedyBasis (translateBlockBody U) G N m s z j
    Γ ⊢[PRAAx] le (monus K one * v) (K * r) ⋏
      le (num 199 * j * a * d) (num 240 * v * l) ⋏ le r v ⋏
      positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r := by
  intro Y z a j r B
  let Q := sourceProjection H T s f
  have rank := projection_rank H T s f hs hp
  have hb1 : Γ ⊢[PRAAx] le one b := le_trans (OrderTactics.one_le_num (by decide)) hb
  have loss := retained_fraction H T s i f _ hs hp hi e per trace (pw_one_le hb1 _) room
  have sub := projected_inside U (matMul A (product T s f) m s s) s pr comm
  have data := translated_basis_with U G zero P Y N m s v y j gs gp pr tr hN sub
  have sel := pool_selection U G H P Q A Y _ N m s s v a b K y l d gs gp hs hp pr
    rank.andE₁ (rationalEq_of_eq tr) hN iso comm hb hv ha rank.andE₂.andE₂ loss kpos kbound
    near first (second_of_single gs gp hs hp hN iso action second) sub
    (candidates_span H P A T m s i f hs hp hi e per) hd rate log
  exact .andI sel.andE₁ (.andI sel.andE₂ data)

#print axioms cyclic_pool_selection

end LeanProofs.IPRA.Analysis.RationalCyclicAction
