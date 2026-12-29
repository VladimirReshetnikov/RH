import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameSliceTransport

/-! # Row sums at a line cut

Routing a form or vector to a destination preserves its weight.
Forward and return rows each count one affine slice. A chart row
counts every nonzero vector, with repeats at equal destinations. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.NaturalHistogram (routed routed_at total_fibers)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r h g : PTm 2} {p t i m x y z : PTm n}

def returnRowData (p t i z : PTm n) :=
  pairT (pw p t) (pairT (rowIncidenceData p t (coordinateRow p t i)) z)

ipra_subst returnRowData [subst_rowIncidenceData,subst_coordinateRow]

theorem formBit_sum (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] ap2 (sumF formBit) (pw p t) (formData p t i) ≐ pw p (pred t) := by
  have a := basisColumn_value_count hp hi (unit_one_lt (le_trans Common.one_le_two hp))
  have b := (frameFiberCount_sum p one t one (basisColumn p t i one) (unit p one)).eqSymm.eqTrans a
  exact (congrAp2 _ (row_size p t) (.eqRefl _)).eqSymm.eqTrans b

theorem forward_mass (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw p t)) ⟶
      lt (inst2 r (var 0) (Syn.shift x)) (Syn.shift m))) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (routed formBit r))) m (forwardData p t i x) ≐ pw p (pred t) :=
  (total_fibers formBit r m (pw p t) (formData p t i) x fit).eqTrans (formBit_sum hp hi)

theorem return_mass (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw p t)) ⟶
      lt (inst2 h (var 0) (Syn.shift z)) (Syn.shift m))) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (routed rowIncidence h))) m (returnRowData p t i z) ≐ pw p (pred t) :=
  (total_fibers rowIncidence h m (pw p t) (rowIncidenceData p t (coordinateRow p t i)) z fit).eqTrans
    (row_incidence_sum_of_mul hp hi (basisColumn_retraction hp hi))

private def chartWeight : PTm 2 := monus one (eqb (var 0) zero)

private theorem chartWeight_at (Z : PTm n) :
    Γ ⊢[PRAAx] inst2 chartWeight Z zero ≐ monus one (eqb Z zero) := by
  ipra_eval! [chartWeight,subst_eqb]

private theorem chartWeight_sum {N : PTm n} (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ap2 (sumF chartWeight) N zero ≐ pred N := by
  refine (SumTactics.sum_shift_of_eq _ (Common.pos_of_one_le hn)).eqTrans ?_
  have a := (chartWeight_at (Γ := Γ) (zero : PTm n)).eqTrans (Common.eqb_compl_zero_of_eq (.eqRefl _))
  refine (congrAdd a ?_).eqTrans (IPRA.zero_add _)
  refine (SumTactics.sum_const_of _ _ one _ ?_).eqTrans (Common.mul_one_right _)
  ipra_enter [_hi]
  rw [inst2_shiftBody]
  exact (chartWeight_at _).eqTrans (Common.eqb_compl_one_of_ne (.impI (succ_ne_zero Prf.hyp0)))

def chartRow (g : PTm 2) := oB (routed chartWeight g)
def chartData (p t y : PTm n) := pairT (pw p t) (pairT zero y)

ipra_subst chartData

theorem chartRow_at (g : PTm 2) (p t y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (chartRow g) k (chartData p t y) ≐ chartCount g p t y k := by
  unfold chartRow chartData chartCount
  refine (oB_at _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hz]
  refine (Fubini.row_pt _ _ _ _).eqTrans ((routed_at _ _ _ _ _ _).eqTrans ?_)
  exact (IPRA.mul_comm _ _).eqTrans ((congrMul (chartWeight_at _) (.eqRefl _)).eqTrans
    (destinationBit_at _ _ _ _).eqSymm)

theorem chart_mass (hp : Γ ⊢[PRAAx] le two p)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw p t)) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift m))) :
    Γ ⊢[PRAAx] ap2 (sumF (chartRow g)) m (chartData p t y) ≐ pred (pw p t) :=
  (total_fibers chartWeight g m (pw p t) zero y fit).eqTrans
    (chartWeight_sum (pw_one_le (le_trans Common.one_le_two hp) t))

#print axioms formBit_sum
#print axioms forward_mass
#print axioms return_mass
#print axioms chartRow_at
#print axioms chart_mass

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
