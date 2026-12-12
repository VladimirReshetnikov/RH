import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplitInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDualBasis

/-! Compute the modular trace inverse from split coordinates.
Write B for the split basis and U for its inverse transpose. The
trace matrix is BᵀJB, where J exchanges the two halves. Its inverse
is UᵀJU. We compute its columns directly by the trace formula for
U, using the stage and place count read from the complement datum.

The two input identities are BUᵀ on split coordinates and UᵀB on
integral coordinates, both modulo D. No invertibility of 2 or
positivity of the two dimensions is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 110000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceInverse

open_ipra
open SpreadNeighborIntegralBasis (Basis data subst_data)
open SpreadNeighborKernel (body_at)
open SpreadNeighborContract (inner)
open SpreadNeighborLinear (contract contract_at summand_at)
open SpreadNeighborTraceTable (gram)
open SpreadNeighborSplitProduct (cross subst_cross evaluate)
open SpreadNeighborSplitInverse (right subst_right slice images)
open SpreadNeighborDualBasis (inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftRow (B U : Basis) (i f N D y j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (cross B (slice U.second) (slice U.first) (Syn.shift i) (Syn.shift f) (Syn.shift j)
      (Syn.shift y) (pairT (var 0) (Syn.shift y))) (Syn.shift D) ≐
    rem (eqb (Syn.shift j) (var 0)) (Syn.shift D))

def coordinates (B U : Basis) (i f N D y : PTm n) :=
  right B U i f N D y ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    leftRow B U (Syn.shift i) (Syn.shift f) (Syn.shift N) (Syn.shift D) (Syn.shift y) (var 0))

ipra_subst leftRow [Syn.subst_shift,Syn.shift_subst,subst_cross]
ipra_subst coordinates [Syn.subst_shift,Syn.shift_subst,subst_right,subst_leftRow]

def matrix (U : Basis) (F : PTm 1) : PTm 2 :=
  let y := sndT (var 1)
  let i := pred (fstT (sndT y))
  let f := inst1 F (sndT (sndT y))
  inst2 (gram U) (fstT (var 1)) (data i f (var 0) y)

theorem matrix_at (U : Basis) (F : PTm 1) (a k i x t : PTm n) :
    let y := pairT t (pairT (succ i) x)
    Γ ⊢[PRAAx] inst2 (matrix U F) k (pairT a y) ≐ inst2 (gram U) a (data i (inst1 F x) k y) := by
  intro y
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT a y] (matrix U F) ≐ _
  simp only [matrix,y,subst_data,subst_inst2,subst_inst1,subst_fstT,subst_sndT,PTm.subst_pred,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,pred_succ] using [subst_data,subst_inst1]

theorem product (B U : Basis) (F : PTm 1) (N j k i x t : PTm n) :
    let y := pairT t (pairT (succ i) x)
    let f := inst1 F x
    Γ ⊢[PRAAx] inst2 (contract (gram B) (matrix U F)) k (pairT N (pairT (data i f j y) y)) ≐
      inner (gram B) (gram U) N (data i f j y) (data i f k y) := by
  intro y f
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  unfold y f
  ipra_enter [ha] using [subst_data,subst_inst1]
  exact (summand_at _ _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) (matrix_at U F _ _ _ _ _)).eqTrans
    (body_at _ _ _ _ _).eqSymm)

variable {B U : Basis} {i f N D y j k : PTm n}

theorem unit (hd : Γ ⊢[PRAAx] le one D) (g : Γ ⊢[PRAAx] coordinates B U i f N D y)
    (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] rem (inner (gram B) (gram U) N (data i f j y) (data i f k y)) D ≐
      rem (eqb j k) D := by
  have v := images k hd g.andE₁
  refine (evaluate (B := B) j hd v.andE₁ v.andE₂).eqTrans ?_
  have r : Γ ⊢[PRAAx] leftRow B U i f N D y j := by
    have h := g.andE₂
    ipra_elim h at j with [hj] using [subst_leftRow]
  ipra_elim r at k with [hk] using [subst_cross]

theorem trace_inverse (B U : Basis) (F : PTm 1) (N D i x t : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    let y := pairT t (pairT (succ i) x)
    let f := inst1 F x
    (Γ ⊢[PRAAx] coordinates B U i f N D y) →
    (Γ ⊢[PRAAx] inverse B (matrix U F) i f N D y) := by
  intro y f g
  unfold y f at g ⊢
  ipra_enter [hj,hk] with [hd,g] using [subst_data,subst_coordinates,subst_inst1]
  exact (congrAp2 remF (product B U F _ _ _ _ _ _) (.eqRefl _)).eqTrans (unit hd g hj hk)

#print axioms trace_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceInverse
