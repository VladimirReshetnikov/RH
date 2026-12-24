import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral

/-! # Bounding a signed row evaluation on integral columns -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (represents)
open RationalColumnHeight (height entries_height)
open RationalEmbeddedLength (entries entries_mul_at)
open RationalGaussianEmbedding (embed embed_equal embed_congr bounded_abs_iff bounded_fraction_iff)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq_at cell_congr)
open RationalMatrixMagnitude (entries_of_cells)
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat_at)

theorem radius {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm n} {a : ZT n}
    (h : Γ ⊢[PRAAx] represents c a one) (H : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed c) H one) (le (zabs a) H) := by
  have b := bounded_fraction_iff H (le_refl one) (le_refl one) h
  refine .andI (.impI ?_) (.impI ?_)
  · exact le_congr (Common.mul_one_right _) (Common.mul_one_right _) (b.wk.iffMp Prf.hyp0)
  · exact b.wk.iffMpr (le_congr (Common.mul_one_right _).eqSymm
      (Common.mul_one_right _).eqSymm Prf.hyp0)

/-- Bounds on the standard columns bound every entry of the row. -/
theorem entries_of_standard {M : PRAModel} {x : M.V} {R d H : PTm 1} (s : PTm 1 → ZT 1)
    (rep : ∀ Z, integerRect Z d one ∈ theory M x →
      represents (dot R d Z) (s Z) one ∈ theory M x)
    (basis : ∀ j, lt j d ∈ theory M x →
      le (zabs (s (stdCol d j))) H ∈ theory M x) :
    entries R one d H ∈ theory M x := by
  apply entries_of_cells
  intro i j hi hj
  have h := rep (stdCol d j) (ipra_fact [hj] => integer_standard hj)
  ipra_derive [hi,hj,h,b := basis j hj]
  have col := matEq_at (matMul_stdCol R one d j hj) (le_refl one) (le_refl one)
  have eq := (colOfMat_at R j one zero (le_refl one)).eqTrans
    (cell_congr (.eqRefl R) (Order.eq_zero_of_lt_one hi).eqSymm (.eqRefl j))
  exact (bounded_abs_iff _ _ (le_refl one)).iffMp
    (bound_congr ((embed_equal _ _ col).eqTrans (embed_congr eq)) (.eqRefl _) (.eqRefl _)
      ((radius h H).iffMpr b))

/-- Test a signed linear form on the standard columns. The row itself can
have arbitrary rational codes, provided its evaluations represent the stated integers. -/
theorem row_bound {M : PRAModel} {x : M.V} {R d Y H : PTm 1} (s : PTm 1 → ZT 1)
    (rep : ∀ Z, integerRect Z d one ∈ theory M x →
      represents (dot R d Z) (s Z) one ∈ theory M x)
    (basis : ∀ j, lt j d ∈ theory M x →
      le (zabs (s (stdCol d j))) H ∈ theory M x)
    (iy : integerRect Y d one ∈ theory M x) :
    le (zabs (s Y)) (d * (H * height Y d)) ∈ theory M x := by
  have er := entries_of_standard s rep basis
  ipra_derive [er,h := rep Y iy]
  exact (radius h _).iffMp
    (entries_mul_at er (entries_height Y d) (le_refl one) (le_refl one))

#print axioms radius
#print axioms entries_of_standard
#print axioms row_bound

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
