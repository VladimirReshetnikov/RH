import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborResidueRecovery

/-! A natural quadratic residue for the full Hermitian
pairing on the centered box. Its magnitude bound reads the
matrix and radius only. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (canonical)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open SpreadOrthogonalProjector (product_canonical subst_adjoint)
open SpreadNeighborIntegral (integer integral subst_integral)
open SpreadNeighborTraceForm (pull)
open SpreadNeighborScalar (residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def outerBody : PTm 2 :=
  let N := fstT (var 1)
  let d := sndT (var 1)
  let T := fstT (fstT d)
  let R := sndT (fstT d)
  let D := fstT (sndT d)
  let w := sndT (sndT d)
  coordinate R D w (var 0) * linear T N R D w (var 0)

def outerCost : PTm 2 :=
  let N := fstT (var 1)
  let d := sndT (var 1)
  sndT d * fee (fstT d) N (sndT d) (var 0)

def quadratic (T N R D w : PTm n) := ap2 (sumF outerBody) N (pairT N (data T R D w))
def budget (T N R : PTm n) := ap2 (sumF outerCost) N (pairT N (pairT T R))

ipra_subst quadratic [subst_data]
ipra_subst budget

theorem outer_at (T N R D w i : PTm n) :
    Γ ⊢[PRAAx] inst2 outerBody i (pairT N (data T R D w)) ≐
      coordinate R D w i * linear T N R D w i := by
  ipra_eval [outerBody,data,subst_coordinate,subst_linear]

theorem outer_cost_at (T N R i : PTm n) :
    Γ ⊢[PRAAx] inst2 outerCost i (pairT N (pairT T R)) ≐ R * fee T N R i := by
  ipra_eval [outerCost,subst_fee]

variable {T N D z : PTm n}

theorem quadratic_at (R w : PTm n) (h : Γ ⊢[PRAAx] integral T N)
    (hd : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] lt zero N) :
    Γ ⊢[PRAAx] tracks (cell (pull T (vector R N w) N) zero zero)
      D (quadratic T N R D w) (budget T N R) := by
  unfold pull
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hn hn] using [subst_tracks]
  refine sum_rule scalarBody outerBody outerCost N _ (pairT N (data T R D w)) (pairT N (pairT T R)) _ hd ?_
  ipra_enter [hi] with [h,hd] using [subst_integral,subst_scalarData,subst_data,subst_tracks,
    subst_vector,subst_rightMap,subst_adjoint]
  ipra_rw [scalar_body_at,outer_at,outer_cost_at] using [subst_tracks]
  exact times_rule hd (digit_row _ _ hd hi) (linear_at _ _ h hd hi)

theorem detected (R w : PTm n) (h : Γ ⊢[PRAAx] integral T N)
    (hd : Γ ⊢[PRAAx] le two D) (hn : Γ ⊢[PRAAx] lt zero N)
    (hz : Γ ⊢[PRAAx] integer z) (zc : Γ ⊢[PRAAx] canonical z)
    (room : Γ ⊢[PRAAx] lt (budget T N R + magnitude z) D)
    (hit : Γ ⊢[PRAAx] rem (quadratic T N R D w) D ≐ rem (residue z D) D) :
    Γ ⊢[PRAAx] cell (pull T (vector R N w) N) zero zero ≐ z :=
  recover hd (quadratic_at R w h (le_trans Common.one_le_two hd) hn)
    (product_canonical _ _ _ _ _ _ _ hn hn) hz zc room hit

#print axioms detected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
