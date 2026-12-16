import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitAdjointPairing
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSeparation

/-! # Cancellation on both sides of a dual action

Testing DᵀE = I against the coordinate vectors also gives EᵀD = I.
Thus each action reflects equality of packed vectors, and no separate
inverse data are needed for the two transport tests. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot (dot dot_comm dot_basis dot_transpose digit digit_ext subst_digit basis_lt
  matVec matVec_lt subst_matVec transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p A B D E : PTm 2} {G q d f u z g j i v x y : PTm n}

private theorem read_digit (x : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] rem (dot q d (pw q i) x) q ≐ digit q x i :=
  (congrAp2 remF (dot_basis x hq hi) (.eqRefl _)).eqTrans
    (Division.rem_idempotent (Common.pos_of_two_le hq))

theorem adjoint_reverse_at (hq : Γ ⊢[PRAAx] le two q)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f) (hv : Γ ⊢[PRAAx] lt v (pw q d)) :
    Γ ⊢[PRAAx] matVec (transpose E) q d (valAt D q d g j z v)
      (pairT q (pairT d (atRow g j z))) ≐ v := by
  have pos := le_trans Common.one_le_two hq
  refine digit_ext pos (matVec_lt _ _ _ _ pos) hv ?_
  ipra_enter [hi] with [hq,pos,adj,hg,hj] using
    [subst_digit,subst_matVec,subst_valAt,subst_atRow,subst_adjointOn]
  refine (read_digit _ hq hi).eqSymm.eqTrans ?_
  refine (dot_transpose E _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (preserves_pairing _ pos adj hg hj (basis_lt hq hi)).eqTrans ?_
  exact (congrAp2 remF (dot_comm _ _ _ _) (.eqRefl _)).eqTrans (read_digit _ hq hi)

theorem adjointOn_symm (hq : Γ ⊢[PRAAx] le two q)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z) :
    Γ ⊢[PRAAx] adjointOn E D G q d f z := by
  unfold adjointOn adjointRow adjointAt
  ipra_enter [hg,hj,hv] with [hq,adj] using
    [subst_adjointOn,subst_matVec,subst_valAt,subst_atRow]
  exact adjoint_reverse_at hq adj hg hj hv

theorem cancel_of_adjoint (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f)
    (hx : Γ ⊢[PRAAx] lt x (pw q d)) (hy : Γ ⊢[PRAAx] lt y (pw q d))
    (h : Γ ⊢[PRAAx] valAt E q d g j z x ≐ valAt E q d g j z y) :
    Γ ⊢[PRAAx] x ≐ y := by
  refine (adjointOn_at adj hg hj hx).eqSymm.eqTrans (Prf.eqTrans ?_ (adjointOn_at adj hg hj hy))
  ipra_rw [h] using [subst_matVec]

theorem eqb_of_adjoint (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z)
    (hg : Γ ⊢[PRAAx] lt g G) (hj : Γ ⊢[PRAAx] lt j f)
    (hx : Γ ⊢[PRAAx] lt x (pw q d)) (hy : Γ ⊢[PRAAx] lt y (pw q d)) :
    Γ ⊢[PRAAx] eqb (valAt E q d g j z x) (valAt E q d g j z y) ≐ eqb x y := by
  ipra_rcases eq_or_ne x y as e | ne with [adj,hg,hj,hx,hy]
  · exact (eqb_of_eq (valAt_congr _ _ _ _ _ _ e)).eqTrans (eqb_of_eq e).eqSymm
  · refine (eqb_of_ne (.impI (ne.wk.impE ?_))).eqTrans (eqb_of_ne ne).eqSymm
    exact cancel_of_adjoint adj.wk hg.wk hj.wk hx.wk hy.wk Prf.hyp0

theorem moves_right_of_adjoint (hq : Γ ⊢[PRAAx] le two q)
    (tr : Γ ⊢[PRAAx] transports p B E G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z) :
    Γ ⊢[PRAAx] moves p B G q d f u z := by
  unfold moves movesRow movesPair movesSlot
  ipra_enter [hg,hh,hj,hv] with [hq,tr,adj] using [subst_transports,subst_adjointOn,subst_moveAt]
  have t := transports_at tr hg hh hj hv
  have pos := le_trans Common.one_le_two hq
  refine (Common.congrEqb t.andE₁ t.andE₂).eqSymm.eqTrans ?_
  exact eqb_of_adjoint adj hg hj (matVec_lt _ _ _ _ pos) (matVec_lt _ _ _ _ pos)

theorem moves_left_of_adjoint (hq : Γ ⊢[PRAAx] le two q)
    (tr : Γ ⊢[PRAAx] transports p A D G q d f u z)
    (adj : Γ ⊢[PRAAx] adjointOn D E G q d f z) :
    Γ ⊢[PRAAx] moves p A G q d f u z :=
  moves_right_of_adjoint hq tr (adjointOn_symm hq adj)

#print axioms adjointOn_symm
#print axioms moves_right_of_adjoint
#print axioms moves_left_of_adjoint

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
