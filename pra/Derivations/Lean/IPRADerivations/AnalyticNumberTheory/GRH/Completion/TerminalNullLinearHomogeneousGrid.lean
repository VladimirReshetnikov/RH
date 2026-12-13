import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousWidth

/-! A rectangular coefficient family can be evaluated as an iterated
finite series along either axis. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalFubini (row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def axisBody (f : PTm 2) : PTm 2 :=
  let v := sndT (var 1)
  seriesValue f (fstT (var 1)) (pairT (var 0) (fstT v)) (sndT v)

def iterated (f : PTm 2) (A B x y z : PTm n) :=
  seriesValue (axisBody f) A (pairT B (pairT x z)) y
ipra_subst iterated [subst_seriesValue]

theorem axis_body_at (f : PTm 2) (B x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (axisBody f) i (pairT B (pairT x z)) ≐
      seriesValue f B (pairT i x) z := by
  simp only [axisBody,inst2,subst_seriesValue,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _)
    (congrPairT (congrPairT (.eqRefl _) (snd_pair _ _).fstE) (snd_pair _ _).sndE)

theorem axis_term_at (f : PTm 2) (B x y z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (seriesEntry (axisBody f)) i (pairT (pairT B (pairT x z)) y) ≐
      qmul (power y i) (seriesValue f B (pairT i x) z) :=
  (series_entry_at _ _ _ _).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (axis_body_at _ _ _ _ _)))

def powerGrid (f : PTm 3) : PTm 3 :=
  let v := sndT (var 2)
  qmul (power (fstT v) (var 0))
    (qmul (inst3 f (var 0) (var 1) (fstT (var 2))) (power (sndT v) (var 1)))

theorem power_grid_at (f : PTm 3) (x y z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 (powerGrid f) i j (pairT x (pairT y z)) ≐
      qmul (power y i) (qmul (inst3 f i j x) (power z j)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,j,pairT x (pairT y z)] (powerGrid f) ≐ _
  simp only [powerGrid,subst_qmul,subst_power,subst_inst3,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (snd_pair _ _).fstE)
    (qmul_congr (congrInst3 f (.eqRefl _) (.eqRefl _) (fst_pair _ _))
      (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (snd_pair _ _).sndE))

#print axioms axis_body_at
#print axioms axis_term_at
#print axioms power_grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
