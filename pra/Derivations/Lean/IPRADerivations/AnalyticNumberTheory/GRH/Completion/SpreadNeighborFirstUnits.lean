import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDeterminantCrop

/-! Any initial segment of standard coordinate rows can be deleted,
together with the corresponding columns. No restriction on
the entries in the remaining rows is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_canonical)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open TerminalFirstBlockDeterminant (scalar_det_first_block zeroAfterFirstColumn)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X M N i j a : PTm n}

def unitRow (X i N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    cell (Syn.shift X) (Syn.shift i) (var 0) ≐ delta (Syn.shift i) (var 0))

def units (X M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ unitRow (Syn.shift X) (var 0) (Syn.shift N))

ipra_subst unitRow [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_delta]
ipra_subst units [Syn.subst_shift,Syn.shift_subst,subst_unitRow]

theorem read_unit (u : Γ ⊢[PRAAx] units X M N) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx] cell X i j ≐ delta i j := by
  have r : Γ ⊢[PRAAx] unitRow X i N := by ipra_elim u at i with [hi] using [subst_unitRow]
  ipra_elim r at j with [hj] using [subst_cell,subst_delta]

private theorem off_first (h : Γ ⊢[PRAAx] le M N) (u : Γ ⊢[PRAAx] units X M N)
    (ha : Γ ⊢[PRAAx] lt a M) (hj : Γ ⊢[PRAAx] lt j (monus N (succ a))) :
    Γ ⊢[PRAAx] cell (crop X a N) zero (succ j) ≐ qzero := by
  have e := le_trans ha h
  have z := lt_of_lt_of_le (Common.lt_succ_of_le (zero_le a)) e
  have p := le_trans (Common.succ_le_succ hj) (Common.monus_succ_lt N a e)
  have v : Γ ⊢[PRAAx] lt (a+succ j) N :=
    lt_congr (.eqRefl _) (eq_add_of_le e).eqSymm (by ipra_le sl hj)
  exact (read X a z p).eqTrans ((cell_congr (.eqRefl _) (add_zero _) (.eqRefl _)).eqTrans
    ((read_unit u ha v).eqTrans (delta_unequal _ _ (Common.ne_of_lt (by ipra_le!)))))

theorem cut (h : Γ ⊢[PRAAx] le M N) (u : Γ ⊢[PRAAx] units X M N)
    (ha : Γ ⊢[PRAAx] lt a M) : Γ ⊢[PRAAx] trailing X a N ≐ trailing X (succ a) N := by
  have e := le_trans ha h
  have z := lt_of_lt_of_le (Common.lt_succ_of_le (zero_le a)) e
  have g : Γ ⊢[PRAAx] zeroAfterFirstColumn (crop X a N) (monus N (succ a)) zero := by
    ipra_enter [hj] with [h,u,ha] using [subst_units,subst_cell,subst_crop,subst_qzero]
    exact off_first h u ha hj
  have d := (read X a z z).eqTrans ((cell_congr (.eqRefl _) (add_zero _) (add_zero _)).eqTrans
    ((read_unit u ha e).eqTrans (delta_equal _ _ (.eqRefl _))))
  exact (at_size _ (Common.monus_succ_of_lt e)).eqTrans ((scalar_det_first_block _ _ g).eqTrans
    ((qmul_congr d (suffix X a (Common.monus_succ_lt N a e))).eqTrans
      ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (scalar_det_canonical _ _)))))

theorem remove (u : Γ ⊢[PRAAx] units X M N) (h : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] scalarDet X N ≐ trailing X M N := by
  ipra_induct_upto M (trivial) using [subst_trailing,subst_scalarDet]
  · exact uncut _ _
  · ipra_step [ih,hj] with [u,h] using [subst_units,subst_trailing,subst_scalarDet]
    exact ih.eqTrans (cut h u hj)

#print axioms remove

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
