import IPRADerivations.Algebra.FiniteSeries.WeightedExchange

/-! Exchange rows and weighted columns when each row has its own
computed parameter. Only the retained cells need to agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem transpose_row (a b : PTm 2) (p F N t h z w : PTm n)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 a (var 0) (Syn.shift z) ≐ inst2 b (Syn.shift h) (pairT (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] jetSum a p F N t z ≐ jetSum (transposeBody b) p F N t (pairT h w) := by
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi]
  exact (row.allOpen.wk.impE hi).eqTrans (transpose_at b _ _ _).eqSymm

theorem weighted_columns (f g a b d : PTm 2) (p F N m t W x y w : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        jetSum a (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift t)
          (inst2 d (var 0) (Syn.shift x))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ weightedSum b (Syn.shift p) (Syn.shift F) (Syn.shift N)
        (Syn.shift m) (Syn.shift W) (pairT (var 0) (Syn.shift w))))
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        inst2 a (var 0) (inst2 d (var 1) (Syn.shift (Syn.shift x))) ≐
        inst2 b (var 1) (pairT (var 0) (Syn.shift (Syn.shift w)))))) :
    Γ ⊢[PRAAx] weightedSum f p F N m W x ≐ jetSum g p F N t y := by
  refine weighted_exchange f g (transposeBody b) b p F N m t W x y w w hp ?_ cols ?_
  · ipra_enter [hh]
    refine (rows.allOpen.wk.impE hh).eqTrans (transpose_row a b _ _ _ _ _ _ _ ?_)
    simpa only [Syn.shift,subst_inst2,Syn.subst_var,Fin.succ_zero_eq_one] using cells.allOpen.wk.impE hh
  · ipra_enter [_hh,_hi]
    exact transpose_at _ _ _ _

#print axioms weighted_columns

end LeanProofs.IPRA.Algebra.FiniteSeries
