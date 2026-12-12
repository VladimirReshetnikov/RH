import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxFourier

/-! Exchange the two sums: a column now holds the quadratic
phase sum over the whole box for a fixed frequency word. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborRankWeights (Program)
open GaussianRationalFiniteSum (sum termsEqual)
open GaussianRationalFubini (row_entry row_sum_at rowFirst columnFirst)
open GaussianRationalTupleExpansion (tupleData tupleBody subst_tupleData)
open TerminalVacuumTorusCycles (tensorBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def arguments (A : Program) (radius : PTm 1) (t w s y : PTm n) :=
  let M := inst1 A.params.forms y
  let N := inst1 A.base.size y
  let x := pairT s y
  let R := inst1 radius x
  let D := modulus A.base.forms A.params.targets M N R x
  let u := frequencies A.base.forms A.params.targets M N R D w x
  tupleData D M (TerminalVacuumTorusCycles.data (phase D M t) D u)

def phases (A : Program) (radius : PTm 1) : PTm 3 :=
  let u := sndT (var 2)
  inst2 (tupleBody tensorBody) (var 1)
    (arguments A radius (fstT (var 2)) (var 0) (fstT u) (sndT u))

ipra_subst arguments [subst_inst1,subst_modulus,subst_frequencies,subst_tupleData,
  TerminalVacuumTorusCycles.subst_data,subst_phase]

theorem phases_at (A : Program) (radius : PTm 1) (t w j s y : PTm n) :
    Γ ⊢[PRAAx] inst3 (phases A radius) w j (pairT t (pairT s y)) ≐
      inst2 (tupleBody tensorBody) j (arguments A radius t w s y) := by
  simp only [phases,inst3,subst_inst2,subst_arguments,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ipra_rw* [fst_pair,snd_pair] using [subst_inst2,subst_arguments]

theorem row_panel (A : Program) (radius : PTm 1) (t w s y : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (phases A radius) w (volume A radius s y) (pairT t (pairT s y)) ≐
      panel A radius t w s y := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (GaussianRationalFubini.rowBody (phases A radius)) (tupleBody tensorBody)
    (volume A radius s y) (pairT w (pairT t (pairT s y))) (arguments A radius t w s y) ?_
  unfold termsEqual
  ipra_enter [_hj] using [subst_volume,subst_arguments]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry _ _ _ _).eqTrans (phases_at A radius _ _ _ _ _)

theorem exchange (A : Program) (radius : PTm 1) (t s y : PTm n) :
    Γ ⊢[PRAAx] columnFirst (phases A radius) (words A radius s y) (volume A radius s y)
      (pairT t (pairT s y)) ≐ fourier A radius t s y := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqSymm.eqTrans ?_
  unfold rowFirst fourier
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_hw] using [subst_words,subst_volume]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at _ _ _ _).eqTrans ((row_panel A radius _ _ _ _).eqTrans
    (panel_at A radius _ _ _ _).eqSymm)

#print axioms exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox
