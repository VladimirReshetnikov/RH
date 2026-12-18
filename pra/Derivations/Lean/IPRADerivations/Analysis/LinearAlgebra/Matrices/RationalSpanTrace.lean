import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularOriginTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct

/-! # Trace formula in a selected regular span

Extend the operator by zero using the selected columns and their
coordinate reader. Summing its diagonal over the identity element
of each copy computes the trace up to the group order. The two spans
in a comparison can have different numbers of copies and dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (multiply_rationalEq_congr rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selected_factorization)
open RationalInvariantSubspace (extension trace_extension preserves_extension selected_image)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (matTrace originBlock)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Span n) {H P T : PTm n}

def originTrace (T : PTm n) :=
  matTrace (originBlock (extension a.basis a.reader T a.rows a.target) a.m a.N) a.m

theorem trace_formula (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (h : Γ ⊢[PRAAx] preserves actions T a.N a.target a.actionCode) :
    Γ ⊢[PRAAx] matTrace T a.target ≐ multiply (a.originTrace T) (natCode a.N) := by
  have img := selected_image _ a.table a.rows a.cols (sym (Γ := Γ) a.rows) (pivots a.rows)
  have ret := (selected_factorization _ a.table a.rows a.cols
    (sym (Γ := Γ) a.rows) (pivots a.rows)).andE₂.andE₂
  have comm := preserves_extension img.andE₂.andE₂.andE₁ img.andE₂.andE₂.andE₂ ret
    (preserves_span a.K a.m a.k a.d a.f a.z hq hp) h
  exact (trace_extension T ret).eqSymm.eqTrans (regular_trace hq hp comm)

theorem projected_formula (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (op : Γ ⊢[PRAAx] preserves actions H a.N a.target a.actionCode)
    (proj : Γ ⊢[PRAAx] preserves actions P a.N a.target a.actionCode) :
    let M := matMul H P a.target a.target a.target
    Γ ⊢[PRAAx] matTrace M a.target ≐ multiply (a.originTrace M) (natCode a.N) :=
  a.trace_formula hq hp (preserves_product op proj)

theorem equal_projected (b : Span n) {K Q : PTm n}
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hq' : Γ ⊢[PRAAx] le two b.q) (hp' : Γ ⊢[PRAAx] le two b.p)
    (size : Γ ⊢[PRAAx] a.N ≐ b.N)
    (op : Γ ⊢[PRAAx] preserves actions H a.N a.target a.actionCode)
    (proj : Γ ⊢[PRAAx] preserves actions P a.N a.target a.actionCode)
    (op' : Γ ⊢[PRAAx] preserves actions K b.N b.target b.actionCode)
    (proj' : Γ ⊢[PRAAx] preserves actions Q b.N b.target b.actionCode)
    (e : Γ ⊢[PRAAx] rationalEq (a.originTrace (matMul H P a.target a.target a.target))
      (b.originTrace (matMul K Q b.target b.target b.target))) :
    Γ ⊢[PRAAx] matTrace (matMul H P a.target a.target a.target) a.target ≐
      matTrace (matMul K Q b.target b.target b.target) b.target := by
  refine (a.projected_formula hq hp op proj).eqTrans (Prf.eqTrans
    (multiply_rationalEq_congr e (rationalEq_of_eq ?_)) (b.projected_formula hq' hp' op' proj').eqSymm)
  ipra_rw [size] using [GaussianRationalSyntheticBounds.subst_natCode]

#print axioms trace_formula
#print axioms projected_formula
#print axioms equal_projected

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span
