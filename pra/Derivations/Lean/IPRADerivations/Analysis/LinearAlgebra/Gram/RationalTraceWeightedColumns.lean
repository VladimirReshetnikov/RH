import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedSeed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartMap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportIsotropic

/-! # Field linearity of the isotropic columns survives the trace weights -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_neg
  isBlockAlgMat_congr_matEq)
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockRank (slice_in_field hcat_field)
open RationalBlockTriangular (matNeg)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a g u h t F T : PTm n}

theorem negative_first {A B : PTm n}
    (field : Γ ⊢[PRAAx] isBlockAlgMat E a u (t+one) h A)
    (eq : Γ ⊢[PRAAx] matEq B A (u*h) (t*h+h)) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u t h (matNeg (subMat B zero zero (u*h) (t*h)) (u*h) (t*h)) := by
  have width : Γ ⊢[PRAAx] t*h+h ≐ (t+one)*h := by ipra_ring
  ipra_rw [width] at eq using [subst_matEq]
  have rows := le_congr (zero_add u).eqSymm (.eqRefl _) (le_refl (Γ := Γ) u)
  have cols := le_congr (zero_add t).eqSymm (.eqRefl _) (le_add_right (Γ := Γ) t one)
  have part := slice_in_field (isBlockAlgMat_congr_matEq (matEq_symm eq) field) rows cols
  ipra_rw [zero_mul h] at part using [subst_isBlockAlgMat,subst_subMat]
  exact isBlockAlgMat_neg part

theorem weighted_columns (y : Coordinates n)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (lin : Γ ⊢[PRAAx] y.linear E a g t u h)
    (hf : Γ ⊢[PRAAx] isBlockAlgMat E a u u h F)
    (nf : Γ ⊢[PRAAx] nonzero (determinant F (u*h))) :
    let d := u*h
    let p := g*h
    let r := t*h
    let x := y.weighted T t h d
    (Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d)) →
    (Γ ⊢[PRAAx] isBlockAlgMat E a u (t+t) h (x.isotropicPair F p h d r)) := by
  intro d p r x nz
  have dim : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  unfold linear at lin
  ipra_rcases lin as ⟨hp,hn,hc,hd⟩
  have seeds := y.weighted_seed dim nz
  have seed := y.seed_field size comm (y.chart_field size hp hn hc hd) seeds.andE₁
  exact hcat_field (negative_first seed seeds.andE₂)
    (negative_first (pull_field comm hf nf seed) (y.weighted_pulled F dim nz))

#print axioms weighted_columns

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
