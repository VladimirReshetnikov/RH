import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartHits
import IPRADerivations.Foundations.BoundedClasses

/-! # Classes determined by the support of a line chart

A vertex reaches itself along its distinguished line. If two vertices
reach a common vertex then their rows both equal its row. Hence the
first reaches the second. These are the two bounded equivalence laws. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E r h : PTm 2} {p t i m x y z j k l : PTm n}

def chartKeys (p t y : PTm n) := pairT (pw p t) y

def chartApart (g : PTm 2) : PTm 3 :=
  eqb (inst2 (chartRow g) (var 1)
    (pairT (fstT (var 2)) (pairT zero (pairT (var 0) (sndT (var 2)))))) zero

ipra_subst chartKeys

theorem chartApart_at (g : PTm 2) (p t y j k : PTm n) :
    Γ ⊢[PRAAx] inst3 (chartApart g) j k (chartKeys p t y) ≐
      eqb (inst2 (chartRow g) k (chartData p t (pairT j y))) zero := by
  change Γ ⊢[PRAAx] Syn.subst ![j,k,chartKeys p t y] (chartApart g) ≐ _
  simp only [chartApart,subst_eqb,subst_inst2,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,PTm.subst_zero]
  exact Common.congrEqb (congrInst2 (chartRow g) (.eqRefl k) (Common.congrPairT (fst_pair (pw p t) y)
    (Common.congrPairT (.eqRefl zero) (Common.congrPairT (.eqRefl j) (snd_pair (pw p t) y))))) (.eqRefl zero)

theorem chartRelated_of_hit
    (hit : Γ ⊢[PRAAx] neg (inst2 (chartRow g) k (chartData p t (pairT j y)) ≐ zero)) :
    Γ ⊢[PRAAx] inst3 (chartApart g) j k (chartKeys p t y) ≐ zero :=
  (chartApart_at _ _ _ _ _ _).eqTrans (eqb_of_ne hit)

theorem hit_of_chartRelated (rel : Γ ⊢[PRAAx] inst3 (chartApart g) j k (chartKeys p t y) ≐ zero) :
    Γ ⊢[PRAAx] neg (inst2 (chartRow g) k (chartData p t (pairT j y)) ≐ zero) :=
  Common.ne_of_eqb_zero ((chartApart_at _ _ _ _ _ _).eqSymm.eqTrans rel)

theorem chartRelated_self (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] inst3 (chartApart g) j j (chartKeys p t y) ≐ zero :=
  chartRelated_of_hit (chartRow_self hp hi (linePaths_at paths hj).andE₁)

theorem chartRelated_join (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (hj : Γ ⊢[PRAAx] lt j m) (hk : Γ ⊢[PRAAx] lt k m)
    (a : Γ ⊢[PRAAx] inst3 (chartApart g) j l (chartKeys p t y) ≐ zero)
    (b : Γ ⊢[PRAAx] inst3 (chartApart g) k l (chartKeys p t y) ≐ zero) :
    Γ ⊢[PRAAx] inst3 (chartApart g) j k (chartKeys p t y) ≐ zero := by
  have u := chartCount_on_support k hp (lineCharts_at charts hj).andE₂ (hit_of_chartRelated a)
  have v := chartCount_on_support k hp (lineCharts_at charts hk).andE₂ (hit_of_chartRelated b)
  have eq : Γ ⊢[PRAAx] inst2 (chartRow g) k (chartData p t (pairT k y)) ≐
      inst2 (chartRow g) k (chartData p t (pairT j y)) :=
    ipra_chain [chartRow_at _ _ _ _ _, ← v, u, ← chartRow_at _ _ _ _ _]
  have self := chartRow_self hp hi (linePaths_at paths hk).andE₁
  exact chartRelated_of_hit (.impI (self.wk.impE (eq.wk.eqTrans Prf.hyp0)))

theorem chart_equivalence (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    Γ ⊢[PRAAx] BoundedClasses.laws (chartApart g) m (chartKeys p t y) := by
  unfold BoundedClasses.laws
  ipra_enter [hj] with [hp,hi,paths,charts] using [subst_chartKeys,subst_linePaths,subst_lineCharts,
    subst_inst3,BoundedClasses.subst_row]
  refine .andI (chartRelated_self hp hi paths hj) ?_
  unfold BoundedClasses.row
  ipra_enter [hk] with [hp,hi,paths,charts,hj] using [subst_chartKeys,subst_linePaths,subst_lineCharts,
    BoundedClasses.subst_common]
  unfold BoundedClasses.common
  ipra_enter [_hl,a,b] with [hp,hi,paths,charts,hj,hk] using [subst_chartKeys,subst_linePaths,
    subst_lineCharts,subst_inst3]
  exact chartRelated_join hp hi paths charts hj hk a b

#print axioms chartApart_at
#print axioms chartRelated_of_hit
#print axioms hit_of_chartRelated
#print axioms chartRelated_self
#print axioms chartRelated_join
#print axioms chart_equivalence

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
