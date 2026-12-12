import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxDigit

/-! Compute each coordinate of a trace matrix applied to the
box vector by one natural dot product modulo D. The sum of the
absolute row entries times R bounds the unreduced coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborResidueMatrix (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (T R D w : PTm n) := pairT (pairT T R) (pairT D w)

def dotBody : PTm 2 :=
  let i := fstT (var 1)
  let d := sndT (var 1)
  let T := fstT (fstT d)
  let R := sndT (fstT d)
  let D := fstT (sndT d)
  let w := sndT (sndT d)
  residue (cell T i (var 0)) D * coordinate R D w (var 0)

def rowCost : PTm 2 :=
  let i := fstT (var 1)
  let d := sndT (var 1)
  magnitude (cell (fstT d) i (var 0)) * sndT d

def linear (T N R D w i : PTm n) := ap2 (sumF dotBody) N (pairT i (data T R D w))
def fee (T N R i : PTm n) := ap2 (sumF rowCost) N (pairT i (pairT T R))

ipra_subst data
ipra_subst linear [subst_data]
ipra_subst fee

theorem dot_at (T R D w i j : PTm n) :
    Γ ⊢[PRAAx] inst2 dotBody j (pairT i (data T R D w)) ≐
      residue (cell T i j) D * coordinate R D w j := by
  ipra_eval [dotBody,data,subst_residue,subst_cell,subst_coordinate]

theorem cost_at (T R i j : PTm n) :
    Γ ⊢[PRAAx] inst2 rowCost j (pairT i (pairT T R)) ≐ magnitude (cell T i j)*R := by
  ipra_eval [rowCost,subst_magnitude,subst_cell]

variable {T N D i : PTm n}

theorem linear_at (R w : PTm n) (h : Γ ⊢[PRAAx] integral T N)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] tracks (cell (rightMap T (vector R N w) N N N) i zero)
      D (linear T N R D w i) (fee T N R i) := by
  have hn : Γ ⊢[PRAAx] lt zero N := le_trans (Common.one_le_succ _) hi
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hn] using [subst_tracks]
  refine sum_rule scalarBody dotBody rowCost N _ (pairT i (data T R D w)) (pairT i (pairT T R)) _ hd ?_
  ipra_enter [hj] with [h,hi,hd] using [subst_integral,subst_scalarData,subst_data,subst_tracks,subst_vector]
  ipra_rw [scalar_body_at,dot_at,cost_at] using [subst_tracks]
  exact times_rule hd (.andI (.andI (entry h hi hj) (.eqRefl _)) (le_refl _)) (digit_column _ _ hd hj)

#print axioms linear_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
