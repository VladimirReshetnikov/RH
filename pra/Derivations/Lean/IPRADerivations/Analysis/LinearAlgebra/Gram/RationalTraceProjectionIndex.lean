import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceStoredTests

/-! # Check the diagonal index directly on the original projection

Both a factorization and a row congruence transfer under entrywise
equality. Apply this separately to the two original motion matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalIntegralPlane (coordinates positiveAction)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V d f q : PTm n} {a : EntryIndex n}

theorem EntryIndex.check_congr (eq : Γ ⊢[PRAAx] matEq U V (two*f+two*f) d)
    (ok : Γ ⊢[PRAAx] a.check V d f q) : Γ ⊢[PRAAx] a.check U d f q := by
  cases a with
  | factor z =>
    have dim : Γ ⊢[PRAAx] two*f+two*f ≐ two*(two*f) := by ipra_ring
    ipra_rw [dim] at eq using [subst_matEq]
    exact .andI ok.andE₁ (.andI ok.andE₂.andE₁
      (.andI (matEq_trans eq ok.andE₂.andE₂.andE₁) ok.andE₂.andE₂.andE₂))
  | rows z =>
    have dim : Γ ⊢[PRAAx] two*f+two*f ≐ two*f+f+f := by ipra_ring
    ipra_rw [dim] at eq using [subst_matEq]
    exact .andI ok.andE₁ (.andI ok.andE₂.andE₁
      (.andI ok.andE₂.andE₂.andE₁ (matEq_trans eq ok.andE₂.andE₂.andE₂)))

theorem TraceDiagram.MotionPair.projection_indices {z : TraceDiagram.MotionPair n}
    {l : TraceDiagram n} {r : PairRow n} {P A : PTm n} {b : EntryIndex n}
    (chart : z.chart = coordinates P r.N l.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N l.g z.blocks (two*r.f))
    (size : z.u = l.g+one+(z.blocks+z.blocks))
    (values : z.hasTests l r)
    (pos : Γ ⊢[PRAAx] le one l.g)
    (hn : Γ ⊢[PRAAx] le one r.N) :
    let h := two*r.f
    let d := z.u*h
    let tests := fun X => projectionRows X r.N l.g z.blocks h d
    (Γ ⊢[PRAAx] a.check (tests z.X) d r.f q ⋏ b.check (tests z.Y) d r.f q) →
    (Γ ⊢[PRAAx] a.check l.left.R d r.f q ⋏ b.check l.right.R d r.f q) := by
  intro h d tests idx
  have dim : Γ ⊢[PRAAx] z.u ≐ l.g+one+(z.blocks+z.blocks) := by rw [size]; exact .eqRefl _
  have eq (X : PTm n) : Γ ⊢[PRAAx] matEq
      ((z.integralModel X h zero).testValues l.g z.u h r.N) (tests X) (h+h) d := by
    apply FrameModel.source_tests (P := P) (A := A) chart _ pos dim hn
    change matMul z.transport X d d d = _
    rw [transport]
    rfl
  rw [values.1,values.2.1]
  exact .andI (EntryIndex.check_congr (eq z.X) idx.andE₁) (EntryIndex.check_congr (eq z.Y) idx.andE₂)

#print axioms EntryIndex.check_congr
#print axioms TraceDiagram.MotionPair.projection_indices

end LeanProofs.IPRA.Analysis.PairedDiscriminants
