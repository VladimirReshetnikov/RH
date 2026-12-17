import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRealColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceChartSizes

/-! # Recover the real basis and both metric bounds from the order -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra

open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockMatrices (subst_hcatMat)
open RationalBlockTriangular (subst_matNeg)
open RationalCoupled (imaginary realDimension realPart)
open RationalDeterminantOrder (dual_bounds)
open RationalMatrixAlgebra (subst_matEq subst_matMul)
open RationalMetricGraph (boundedOrder unitTop)
open RationalPrimeValuation (subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open RationalStarAlgebraTraceForm (isStarAlg basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {f X q M i : PTm n}

theorem selected_columns (s : TracePair n)
    (star : Γ ⊢[PRAAx] isStarAlg s.E s.a s.C (two*f))
    (unit : Γ ⊢[PRAAx] imaginary s.E s.a s.C (two*f) i) :
    Γ ⊢[PRAAx] s.realColumns (two*f) f (realPart s.C (two*f)) i := by
  have cols := s.select_real star unit
  have dim : Γ ⊢[PRAAx] realDimension s.C (two*f) ≐ f := by
    apply Common.two_mul_cancel
    exact Prf.eqTrans (by ipra_ring) cols.andE₁.eqSymm
  dsimp only [TracePair.realColumns] at cols
  ipra_rw [dim] at cols using [subst_matEq,subst_matMul,subst_matNeg,subst_nonzero,
    subst_determinant,subst_hcatMat]
  exact cols

def orderData (p : TraceProgram n) (f X q M i : PTm n) :=
  let h := two*f
  isRatField p.E p.a h ⋏ boundedOrder p.E p.a p.C h X q M ⋏ imaginary p.E p.a p.C h i

theorem of_order (N : PTm n) (data : Γ ⊢[PRAAx] p.orderData f X q M i) :
    let h := two*f
    Γ ⊢[PRAAx] p.fieldData h ⋏ unitTop p.E h ⋏ p.realData N f (realPart p.C h) i := by
  intro h
  dsimp only [orderData] at data
  ipra_rcases data as ⟨field,order,unit⟩
  unfold boundedOrder at order
  ipra_rcases order as ⟨_,star,basis,ic,top,witness⟩
  have bounds := dual_bounds (basisTraceGram_symmetric _ _ _ _ star) witness
  have cols := selected_columns (p.moving p.U N h) star unit
  exact .andI (.andI field (.andI star (.andI basis (.andI ic bounds.andE₁))))
    (.andI top (.andI bounds.andE₂ cols))

#print axioms selected_columns
#print axioms of_order

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
