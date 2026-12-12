import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceInverse

/-! Right multiplication by the trace inverse exchanges the two
split rows. Apply the row equality to a lifted column by interchanging
the finite sums. Only BUᵀ = I on split coordinates is used here. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProjection

open_ipra
open SpreadNeighborIntegralBasis (Basis data subst_data)
open SpreadNeighborKernel (body_at)
open SpreadNeighborLinear (contract contract_at summand_at exchange)
open SpreadNeighborContract (inner)
open SpreadNeighborTraceTable (gram)
open SpreadNeighborTraceInverse (matrix matrix_at)
open SpreadNeighborSplitInverse (component subst_component read slice_at)
open SpreadNeighborDualBasis (lifted)
open SpreadNeighborResidueMatrix (linear subst_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (Q V A : PTm 2) (N D y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (inst2 (contract Q V) (var 0) (pairT (Syn.shift N) (pairT (Syn.shift z) (Syn.shift y))))
      (Syn.shift D) ≐ rem (inst2 A (var 0) (Syn.shift z)) (Syn.shift D))

ipra_subst row [Syn.subst_shift,Syn.shift_subst]

theorem evaluate (Q V A : PTm 2) (N D y z X R j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] row Q V A N D y z) (c : Γ ⊢[PRAAx] lifted V N D y X R j) :
    Γ ⊢[PRAAx] rem (linear Q N D z R j) D ≐ rem (linear A N D z X j) D := by
  have e : Γ ⊢[PRAAx] linear Q N D z R j ≐
      linear (contract Q V) N D (pairT N (pairT z y)) X j := by
    refine exchange _ _ _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [ha] using [subst_linear]
    exact (SpreadNeighborResidueMatrix.body_at _ _ _ _ _ _).eqTrans
      (congrMul (.eqRefl _) (c.allOpen.wk.impE ha))
  refine (congrAp2 remF e (.eqRefl D)).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hD) ?_
  ipra_enter [ha] with [hD]
  refine (congrAp2 remF (SpreadNeighborResidueMatrix.body_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (.eqTrans ?_ (congrAp2 remF (SpreadNeighborResidueMatrix.body_at _ _ _ _ _ _).eqSymm (.eqRefl _)))
  exact rem_mul_congr (Common.pos_of_one_le hD) (h.allOpen.wk.impE ha) (.eqRefl _)

theorem product (Q : PTm 2) (U : Basis) (F : PTm 1) (N i x t z k : PTm n) :
    let y := pairT t (pairT (succ i) x)
    Γ ⊢[PRAAx] inst2 (contract Q (matrix U F)) k (pairT N (pairT z y)) ≐
      inner Q (gram U) N z (data i (inst1 F x) k y) := by
  intro y
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  unfold y
  ipra_enter [ha] using [subst_data,subst_inst1]
  exact (summand_at _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (matrix_at U F _ _ _ _ _)).eqTrans
    (body_at _ _ _ _ _).eqSymm)

theorem exchange_rows (B U : Basis) (F : PTm 1) (N D i x t l a : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hl : Γ ⊢[PRAAx] lt l (inst1 F x))
    (ha : Γ ⊢[PRAAx] lt a (succ i)) :
    let y := pairT t (pairT (succ i) x)
    let z := pairT a (pairT l y)
    let V := matrix U F
    (Γ ⊢[PRAAx] component B U i (inst1 F x) N D y l a) →
    (Γ ⊢[PRAAx] row B.first V U.second N D y z ⋏ row B.second V U.first N D y z) := by
  intro y z V h
  unfold z y at *
  refine .andI ?_ ?_
  all_goals
    ipra_enter [hk] with [hD,h,hl,ha] using [subst_component,subst_inst1]
    have e := read (var 0) hD h hl ha
  · exact (congrAp2 remF (product B.first U F _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (e.andE₁.eqTrans (congrAp2 remF (slice_at _ _ _ _ _) (.eqRefl _)))
  · exact (congrAp2 remF (product B.second U F _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (e.andE₂.eqTrans (congrAp2 remF (slice_at _ _ _ _ _) (.eqRefl _)))

#print axioms evaluate
#print axioms exchange_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProjection
