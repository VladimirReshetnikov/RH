import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurEntry

/-! # Compute the rational coefficient directly from its signed samples -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7700

namespace LeanProofs.IPRA.Analysis.SchurSum.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (Direction)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalEnergyComparison (majorizes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D R P C N f i y : PTm n}

def code (a : Samples) : PTm 2 :=
  normalize (a.signed.sum a.length (pairT (var 0) (var 1))) a.divisor

theorem code_at (a : Samples) (i y : PTm n) :
    Γ ⊢[PRAAx] inst2 a.code i y ≐
      normalize (a.signed.sum (inst2 a.length i y) (pairT i y)) (inst2 a.divisor i y) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,y] a.code ≐ _
  simp only [code,subst_normalize,ZB.subst_sum,subst_pairT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

def inputs (a : Samples) (s t : Direction n) (i N f y D R P C : PTm n) :=
  let w := inst2 a.length i y
  let p := pairT i y
  let q := inst2 a.divisor i y
  let L := inst2 a.left i y
  let K := inst2 a.right i y
  le one q ⋏ majorizes a.signed a.pair.amplitude w p p ⋏ a.pair.ratios w p P C ⋏
  le (s.divisor i N*ap2 (sumF a.pair.first) w p) (s.value i f*L) ⋏
  le (t.divisor i N*ap2 (sumF a.pair.second) w p) (t.value i f*K) ⋏
  le (D*C*(L*K)) (R*P*pw q two)

theorem check_code (a : Samples) (s t : Direction n)
    (h : Γ ⊢[PRAAx] a.inputs s t i N f y D R P C) :
    Γ ⊢[PRAAx] a.checks s t i N f (inst2 a.code i y) (inst2 a.length i y) (pairT i y)
      (inst2 a.divisor i y) (inst2 a.left i y) (inst2 a.right i y) D R P C := by
  refine .andI h.andE₁ (.andI ?_ h.andE₂)
  ipra_rw [code_at] using [RationalArithmetic.subst_represents]
  exact normalize_preserves_value _ _ h.andE₁

theorem computed_prices (a : Samples) (s t : Direction n) (hp : Γ ⊢[PRAAx] le one P)
    (data : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      a.inputs (liftDir s) (liftDir t) (var 0) (Syn.shift N) (Syn.shift f) (Syn.shift y)
        (Syn.shift D) (Syn.shift R) (Syn.shift P) (Syn.shift C))) :
    Γ ⊢[PRAAx] localPrices s t a.code N f y D R := by
  refine a.prices (y := y) (C := C) s t hp ?_
  unfold table
  dsimp only
  exact .allI (.impI (a.check_code _ _ (data.allOpen.wk.impE Prf.hyp0)))

#print axioms computed_prices

end LeanProofs.IPRA.Analysis.SchurSum.Samples
