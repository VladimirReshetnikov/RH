import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanTrace

/-! # Relative-position operators on selected spans

Index a list of commuting tests by an arbitrary natural number. The
body receives the two copy indices and relative group element as its
first argument, and the pair of test index and parameters as its second.
Compression works even when a test does not preserve the chosen span. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_factorization)
open RationalInvariantSubspace (restrict subst_restrict preserves_restriction selected_image)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelFamily (H : PTm 2) : PTm 2 :=
  let m := fstT (var 1)
  let N := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  kernel H m m N (fstT w) (pairT (var 0) (sndT w))

theorem kernelFamily_at (H : PTm 2) (i m N u x : PTm n) :
    Γ ⊢[PRAAx] inst2 (kernelFamily H) i (data m N (pairT u x)) ≐
      kernel H m m N u (pairT i x) := by
  ipra_eval [kernelFamily,data,subst_kernel]

namespace Span

variable (a : Span n)

def operators (H : PTm 2) := RationalInvariantSubspace.action (kernelFamily H)

def operatorCode (x : PTm n) :=
  RationalInvariantSubspace.data a.basis a.reader a.rows a.target (data a.m a.N (pairT a.args x))

theorem operator_at (H : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (operators H) i (a.operatorCode x) ≐
      restrict a.basis a.reader (kernel H a.m a.m a.N a.args (pairT i x)) a.rows a.target := by
  unfold operators operatorCode
  ipra_rw [RationalInvariantSubspace.eval_action,kernelFamily_at] using [subst_restrict]

theorem operator_preserves (H : PTm 2) (i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    Γ ⊢[PRAAx] preserves actions (inst2 (operators H) i (a.operatorCode x))
      a.N a.target a.actionCode := by
  ipra_rw [operator_at] using [subst_preserves]
  have img := selected_image _ a.table a.rows a.cols (sym (Γ := Γ) a.rows) (pivots a.rows)
  have ret := (selected_factorization _ a.table a.rows a.cols
    (sym (Γ := Γ) a.rows) (pivots a.rows)).andE₂.andE₂
  exact preserves_restriction img.andE₂.andE₂.andE₁ img.andE₂.andE₂.andE₂ ret
    (preserves_span a.K a.m a.k a.d a.f a.z hq hp)
    (preserves_kernel H a.m a.d a.f (pairT i x) hq hp)

#print axioms kernelFamily_at
#print axioms operator_at
#print axioms operator_preserves

end Span

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
