import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartMean
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Representatives of line chart classes

Assume every nonzero vector stays in the class of its starting vertex,
and every vertex reaches its class representative. Transport along a
witness for that representative identifies the two destination counts. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g q a D E : PTm 2} {p t m d y w j l Z : PTm n}

def chartClass (g q : PTm 2) (p t j y w : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶ neg (var 0 ≐ zero) ⟶
    inst2 q (inst2 g (var 0) (pairT (Syn.shift j) (Syn.shift y))) (Syn.shift w) ≐
      inst2 q (Syn.shift j) (Syn.shift w))

def chartFibers (g q a : PTm 2) (p t m d y w : PTm n) :=
  embeds a q d m w ⋏ Fm.all (lt (var 0) (Syn.shift m) ⟶
    lt (inst2 q (var 0) (Syn.shift w)) (Syn.shift d) ⋏
    chartClass g q (Syn.shift p) (Syn.shift t) (var 0) (Syn.shift y) (Syn.shift w) ⋏
    neg (inst2 (chartRow g) (inst2 a (inst2 q (var 0) (Syn.shift w)) (Syn.shift w))
      (chartData (Syn.shift p) (Syn.shift t) (pairT (var 0) (Syn.shift y))) ≐ zero))

ipra_subst chartClass [Syn.shift_subst,Syn.subst_shift,subst_inst2]
ipra_subst chartFibers [Syn.shift_subst,Syn.subst_shift,subst_embeds,subst_chartClass,
  subst_chartData,subst_inst2]

theorem chartClass_at (cl : Γ ⊢[PRAAx] chartClass g q p t j y w)
    (hz : Γ ⊢[PRAAx] lt Z (pw p t)) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero)) :
    Γ ⊢[PRAAx] inst2 q (inst2 g Z (pairT j y)) w ≐ inst2 q j w := by
  ipra_elim cl at Z with [hz,nz] using [chartClass,subst_inst2]

theorem chartFibers_at (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (inst2 q j w) d ⋏ chartClass g q p t j y w ⋏
      neg (inst2 (chartRow g) (inst2 a (inst2 q j w) w) (chartData p t (pairT j y)) ≐ zero) := by
  have h := data.andE₂
  ipra_elim h at j with [hj] using [subst_chartClass,subst_chartData,subst_inst2]

theorem chartClass_support (cl : Γ ⊢[PRAAx] chartClass g q p t j y w)
    (hit : Γ ⊢[PRAAx] neg (inst2 (chartRow g) l (chartData p t (pairT j y)) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 q l w ≐ inst2 q j w := by
  have v := chartWitness_spec hit
  exact (congrInst2 q v.andE₂.andE₂.eqSymm (.eqRefl w)).eqTrans
    (chartClass_at cl v.andE₁ v.andE₂.andE₁)

theorem chart_representative_count (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (data : Γ ⊢[PRAAx] chartFibers g q a p t m d y w)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] chartCount g p t (pairT (inst2 a (inst2 q j w) w) y) k ≐
      chartCount g p t (pairT j y) k :=
  chartCount_on_support k hp (lineCharts_at charts hj).andE₂ (chartFibers_at data hj).andE₂.andE₂

#print axioms chartClass_at
#print axioms chartFibers_at
#print axioms chartClass_support
#print axioms chart_representative_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
