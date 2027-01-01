import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Core.Chain

/-! # Sign changes of Gaussian matrices

A scalar of unit modulus preserves the Gram matrix even for raw input
codes. Recovering the original entries after two sign changes additionally
requires them to be canonical. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedGram

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalConjugation (point point_congr point_one point_negative)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarColumnSelection (negative_both_product)
open SpreadCodedMatrixAlgebra (canonicalCells matScale matScale_congr matScale_mul matScale_one
  same_refl adjoint_scale rightMap_scale_left rightMap_scale_right rightMap_canonical)
open SpreadMatrixTrace (same chain post right_map_code)
open SpreadOrthogonalProjector (adjoint gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s t X m k : PTm n}

theorem cancel_scales (h : Γ ⊢[PRAAx] qmul s t ≐ qone)
    (hc : Γ ⊢[PRAAx] canonicalCells X m k) :
    Γ ⊢[PRAAx] same (matScale s (matScale t X m k) m k) X m k :=
  ipra_chain chain [matScale_mul s t X m k,matScale_congr h (same_refl X m k),matScale_one X m k hc]

theorem gram_scale (s X m k : PTm n) :
    Γ ⊢[PRAAx] same (gram (matScale s X m k) m k)
      (matScale (qmul (point s) s) (gram X m k) k k) k k := by
  let Y := adjoint X m k
  exact ipra_chain chain [post (matScale s X m k) k (adjoint_scale s X m k),
    rightMap_scale_left (point s) Y (matScale s X m k) k m k,
    matScale_congr (.eqRefl _) (rightMap_scale_right s Y X k m k),
    matScale_mul (point s) s (gram X m k) k k]

theorem gram_phase (X m k : PTm n) (h : Γ ⊢[PRAAx] qmul (point s) s ≐ qone) :
    Γ ⊢[PRAAx] gram (matScale s X m k) m k ≐ gram X m k := by
  apply right_map_code
  exact ipra_chain chain [gram_scale s X m k,matScale_congr h (same_refl _ _ _),
    matScale_one _ _ _ (rightMap_canonical _ _ _ _ _)]

theorem square (h : Γ ⊢[PRAAx] (s ≐ qone) ⋎ (s ≐ qnegative qone)) :
    Γ ⊢[PRAAx] qmul s s ≐ qone := by
  refine Prf.eqTrans ?_ (qmul_one_right qone qone_canonical)
  ipra_cases h as [pos,neg]
  · exact qmul_congr pos pos
  · exact (qmul_congr neg neg).eqTrans (negative_both_product _ _)

theorem twice (h : Γ ⊢[PRAAx] (s ≐ qone) ⋎ (s ≐ qnegative qone))
    (hc : Γ ⊢[PRAAx] canonicalCells X m k) :
    Γ ⊢[PRAAx] same (matScale s (matScale s X m k) m k) X m k :=
  cancel_scales (square h) hc

theorem gram_sign (X m k : PTm n) (h : Γ ⊢[PRAAx] (s ≐ qone) ⋎ (s ≐ qnegative qone)) :
    Γ ⊢[PRAAx] gram (matScale s X m k) m k ≐ gram X m k := by
  refine gram_phase X m k ((qmul_congr ?_ (.eqRefl _)).eqTrans (square h))
  ipra_cases h as [pos,neg]
  · exact ipra_chain [point_congr pos,point_one,← pos]
  · exact ipra_chain [point_congr neg,point_negative _,negative_congr point_one,← neg]

#print axioms cancel_scales
#print axioms gram_scale
#print axioms gram_phase
#print axioms square
#print axioms twice
#print axioms gram_sign

end LeanProofs.IPRA.Analysis.GaussianSignedGram
