import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedChecks

/-! # Evaluate both cut sizes on any representative of the product matrix

Changing the representative changes neither the full determinant nor
the term computed with the trace adjoint. The clearing factor N^h on
the term and index stays in the common lift equations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalStarAlgebraTraceForm (basisTraceGram starAdjoint starAdjoint_congr_matEq)
open TracePair (frameTerm productMinor frameTerm_congr productMinor_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {c : TraceLift.Corrections n} {s : FrameInput n}
variable {U O u N f M : PTm n}

def productGeometry (p : TraceProgram n) (l : TraceLift n) (x : CutData n) (c : TraceLift.Corrections n)
    (z : FrameModel n) (U O u N f M : PTm n) :=
  let h := two*f
  let P := starAdjoint (basisTraceGram p.E p.C h) M (z.blocks+one) (z.blocks+one) h
  p.liftGeometryAt l x c z U O u N f (frameTerm M P N z.blocks h) (pw N h) (productMinor M z.blocks h)

theorem lift_of_product
    (eq : let h := two*f
          let r := z.blocks*h
          let Y := z.chart.pulled z.motion (p.g*h) h (u*h) r
          Γ ⊢[PRAAx] matEq (z.chart.products Y N h r (u*h)) M (r+h) (r+h))
    (index : let h := two*f
             Γ ⊢[PRAAx] z.clearedIndex s.columns (u*h) s.width N h ≐ pw N h)
    (lift : Γ ⊢[PRAAx] p.productGeometry l x c z U O u N f M) :
    Γ ⊢[PRAAx] p.liftGeometry l x c z s U O u N f := by
  let h := two*f
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion (p.g*h) h (u*h) r
  let A := z.chart.products Y N h r (u*h)
  have dim : Γ ⊢[PRAAx] (z.blocks+one)*h ≐ z.blocks*h+h := by ipra_ring
  have same : Γ ⊢[PRAAx] matEq A M ((z.blocks+one)*h) ((z.blocks+one)*h) := by
    ipra_rw [dim] using [subst_matEq]
    exact eq
  have adj := starAdjoint_congr_matEq (basisTraceGram p.E p.C h) same
  have term := frameTerm_congr N same adj
  have minor := productMinor_congr same
  dsimp only [productGeometry,liftGeometryAt] at lift
  ipra_rcases lift as ⟨act,size,idx,vol,test,proj⟩
  exact .andI act (.andI (size.eqTrans (congrMul (.eqRefl _) term.eqSymm))
    (.andI (idx.eqTrans index.eqSymm) (.andI (vol.eqTrans minor.eqSymm) (.andI test proj))))

#print axioms lift_of_product

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
