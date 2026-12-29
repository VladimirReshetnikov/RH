import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDirectCoarse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDirectComparison
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratorCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanRestriction

/-! # Original product rows for two fixed generators

At degree i compare the self-adjoint sums formed from the i-th powers.
Use the marked means on the original spaces to remove the adjoints.
This recovers the traces of the unsymmetrized powers. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalCyclicAction (projectedTrace)
open RationalEqualizerTrace
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (powerTest subst_powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a U V : PTm 2}
  {q p d f w H J r s x y Z B c G₁ K₁ T₁ S₁ e₁ G₂ K₂ T₂ S₂ e₂ δ i k : PTm n}

def generatorRowsAt (U V : PTm 2) (q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y i : PTm n) :=
  let m := r+s
  slotProductRows U V q p d f Z (powerTest G₁ K₁ r i) T₁ (powerTest G₂ K₂ s i) T₂ r s x y
    (succ (((m*m)*(m*m))*two)) (m*m)

def generatorRows (U V : PTm 2) (q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y k : PTm n) :=
  Fm.all (le (var 0) (Syn.shift k) ⟶
    generatorRowsAt U V (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift Z)
      (Syn.shift G₁) (Syn.shift K₁) (Syn.shift T₁) (Syn.shift G₂) (Syn.shift K₂) (Syn.shift T₂)
      (Syn.shift r) (Syn.shift s) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst generatorRowsAt [subst_slotProductRows,subst_powerTest,InductTactics.subst_two]
ipra_subst generatorRows [Syn.shift_subst,Syn.subst_shift,subst_generatorRowsAt]

theorem generatorRows_at
    (rows : Γ ⊢[PRAAx] generatorRows U V q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y k)
    (hi : Γ ⊢[PRAAx] le i k) :
    Γ ⊢[PRAAx] generatorRowsAt U V q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y i := by
  ipra_elim rows at i with [hi] using [generatorRows,subst_generatorRowsAt]

theorem mean_trace_of_generatorRowsAt
    (left : Γ ⊢[PRAAx] generatorCut G₁ K₁ T₁ S₁ e₁ c δ r)
    (right : Γ ⊢[PRAAx] generatorCut G₂ K₂ T₂ S₂ e₂ c δ s)
    (mh : Γ ⊢[PRAAx] generatorMark G₁ K₁ T₁ H r) (mj : Γ ⊢[PRAAx] generatorMark G₂ K₂ T₂ J s)
    (data : Γ ⊢[PRAAx] slotComparison a U V q p d f w H J r s x y Z B)
    (rows : Γ ⊢[PRAAx] generatorRowsAt U V q p d f Z G₁ K₁ T₁ G₂ K₂ T₂ r s x y i) :
    Γ ⊢[PRAAx] projectedTrace K₁ (matMul e₁ H r r r) r i ≐ projectedTrace K₂ (matMul e₂ J s s s) s i := by
  have l := generatorCut_at i left mh
  have t := generatorCut_at i right mj
  have cmp := direct_comparison l.andE₁ t.andE₁ left.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₁
    l.andE₂ t.andE₂ mh.andE₁.andE₂ mj.andE₁.andE₂ data rows
  have sh := (generatorCut_mean left mh).andE₂.andE₂.andE₂
  have sj := (generatorCut_mean right mj).andE₂.andE₂.andE₂
  exact trace_of_coarseTest left.andE₁ left.andE₂.andE₁ right.andE₁ right.andE₂.andE₁ sh sj
    (coarseTest_of_direct_sum l.andE₁ t.andE₁ cmp
      (powerLift_identity G₁ K₁ _ r i) (powerLift_identity G₂ K₂ _ s i))

#print axioms generatorRows_at
#print axioms mean_trace_of_generatorRowsAt

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
