import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalProducts

/-! The first component of the split neighbor is exactly the
image of A. The scalar in the line membership test gives an
explicit input supported on the pivot coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalLine

open_ipra
open SpreadNeighborGenerator (payload subst_payload position subst_position inside)
open SpreadNeighborNormalMatrix (A)
open SpreadNeighborNormalAction (flip first)
open SpreadNeighborPlaces (multiple)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborRebase (image input image_at subst_input)
open SpreadNeighborTest (data test test_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axis (a j : PTm n) := data a j zero j

ipra_subst axis [SpreadNeighborTest.subst_data]

theorem axis_at (a j : PTm n) : Γ ⊢[PRAAx] inst2 test j (axis a j) ≐ a := by
  unfold axis
  ipra_rw [test_at,eqb_of_eq (.eqRefl j)]
  ipra_ring

theorem action (v w : PTm 2) (p i x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (image (transpose (A v)) w) k (input i (payload p i x) y) ≐
      inst2 w (position v p i x) y * inst2 v k x :=
  (image_at _ _ _ _ _ _).eqTrans ((flip _ _ _ _ _).eqTrans
    ((first v w p i x k y).eqTrans (mul_comm _ _)))

theorem included (v w : PTm 2) (p i x y : PTm n) :
    Γ ⊢[PRAAx] multiple v (image (transpose (A v)) w) p i x
      (input i (payload p i x) y) (inst2 w (position v p i x) y) := by
  ipra_enter [hk] using [subst_input,subst_payload,subst_position]
  exact congrAp2 remF (action _ _ _ _ _ _ _) (.eqRefl _)

theorem preimage (v w : PTm 2) (p i x y a k : PTm n)
    (h : Γ ⊢[PRAAx] multiple v w p i x y a) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    let b := axis a (position v p i x)
    Γ ⊢[PRAAx] rem (inst2 (image (transpose (A v)) test) k (input i (payload p i x) b)) (p*p) ≐
      rem (inst2 w k y) (p*p) := by
  dsimp only
  ipra_rw [action,axis_at]
  apply Prf.eqSymm
  ipra_elim h at k with [hk] using [multiple]

#print axioms included
#print axioms preimage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalLine
