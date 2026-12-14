import IPRADerivations.Algebra.FiniteSeries.WeightedSum
import IPRADerivations.Algebra.FiniteSeries.SumTranspose

/-! Exchange a weighted sum of rows with the ordinary sum of its
weighted columns. The same weight is used throughout each row. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody (b : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let u := sndT (var 1)
  inst2 b (var 0) (pairT (fstT u) (pairT i (sndT u)))

omit [Coefficients] in
private theorem column_at (b : PTm 2) (p F N W w i h : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody b) h (pairT i (weightedData p F N W w)) ≐
      inst2 b h (weightedData p F N W (pairT i w)) := by
  ipra_eval [columnBody,subst_inst2]
  refine congrInst2 b (.eqRefl _) ?_
  unfold weightedData
  ipra_rw [snd_pair,fst_pair,fst_pair,snd_pair] using [subst_pairT]

private theorem column_sum (b : PTm 2) (p F N m W w i : PTm n) :
    Γ ⊢[PRAAx] jetSum (columnBody (weightedBody b)) p F N m (pairT i (weightedData p F N W w)) ≐
      weightedSum b p F N m W (pairT i w) := by
  unfold weightedSum
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_weightedData]
  exact column_at _ _ _ _ _ _ _ _

private theorem weighted_row (a b : PTm 2) (p F N t W z w h : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 a (var 0) (pairT (Syn.shift h) (Syn.shift z)) ≐
      inst2 b (Syn.shift h) (pairT (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] jetScale p F N (entry W h) (jetSum a p F N t (pairT h z)) ≐
      jetSum (transposeBody (columnBody (weightedBody b))) p F N t
        (pairT h (weightedData p F N W w)) := by
  refine jet_sum_scale _ _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [hi] using [subst_weightedData,subst_entry]
  refine (jet_scale_congr _ _ _ (.eqRefl _) (row.allOpen.wk.impE hi)).eqTrans ?_
  exact ((transpose_at _ _ _ _).eqTrans
    ((column_at _ _ _ _ _ _ _ _).eqTrans (weighted_at _ _ _ _ _ _ _))).eqSymm

theorem weighted_exchange (f g a b : PTm 2) (p F N m t W x y z w : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        jetSum a (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift t) (pairT (var 0) (Syn.shift z))))
    (cols : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ weightedSum b (Syn.shift p) (Syn.shift F) (Syn.shift N)
        (Syn.shift m) (Syn.shift W) (pairT (var 0) (Syn.shift w))))
    (cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift t)) ⟶
        inst2 a (var 0) (pairT (var 1) (Syn.shift (Syn.shift z))) ≐
        inst2 b (var 1) (pairT (var 0) (Syn.shift (Syn.shift w)))))) :
    Γ ⊢[PRAAx] weightedSum f p F N m W x ≐ jetSum g p F N t y := by
  have flip := nested_transpose (columnBody (weightedBody b)) p F N t m (weightedData p F N W w) hp
  refine Prf.eqTrans ?_ (flip.eqSymm.eqTrans (nested_sum_of_rows g _ _ _ _ _ _ _ _ ?_).eqSymm)
  · unfold weightedSum
    refine nested_sum_of_rows _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [hh] with [hp] using [subst_weightedData]
    have row := cells.allOpen.wk.impE hh
    refine (weighted_at f _ _ _ _ _ _).eqTrans ?_
    refine (jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hh)).eqTrans ?_
    exact weighted_row _ _ _ _ _ _ _ _ _ _ hp row
  · ipra_enter [hi] using [subst_weightedData]
    exact (cols.allOpen.wk.impE hi).eqTrans (column_sum _ _ _ _ _ _ _ _).eqSymm

#print axioms weighted_exchange

end LeanProofs.IPRA.Algebra.FiniteSeries
