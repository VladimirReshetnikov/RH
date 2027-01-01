import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIdentityGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIsometryLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedGram

/-! # Equality up to phase for normalized columns

If the pairing of two unit columns is a unit scalar, the second column
is the first scaled by that scalar. Only the second column needs
canonical entries, since scaling normalizes the first. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianSignedGramLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianInverseBinomialRows (negative_congr)
open GaussianMatrixEnergy (gram_matId)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_one point_negative)
open GaussianRationalHorner (qmul)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalMetric (qnegative)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianSignedGram (gram_phase square)
open SpreadCodedMatrixAlgebra (canonicalCells matId matId_at matScale matScale_at matScale_canonical
  adjoint_scale rightMap_scale_left rightMap_id_right)
open SpreadMatrixTrace (same row chain flip post read)
open SpreadOrthogonalProjector (adjoint gram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y m s : PTm n}

theorem same_one {A B : PTm n} (e : Γ ⊢[PRAAx] cell A zero zero ≐ cell B zero zero) :
    Γ ⊢[PRAAx] same A B one one := by
  unfold same row
  ipra_enter [hi,hj] with [e] using [subst_cell]
  ipra_rw [Order.eq_zero_of_lt_one hi,Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact e

theorem of_phase (hX : Γ ⊢[PRAAx] gram X m one ≐ matId one)
    (hY : Γ ⊢[PRAAx] gram Y m one ≐ matId one) (cY : Γ ⊢[PRAAx] canonicalCells Y m one)
    (pair : Γ ⊢[PRAAx] cell (rightMap (adjoint X m one) Y one m one) zero zero ≐ s)
    (unit : Γ ⊢[PRAAx] qmul (point s) s ≐ qone) :
    Γ ⊢[PRAAx] same Y (matScale s X m one) m one := by
  have hJ := (gram_phase X m one unit).eqTrans hX
  have hz : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine chain (flip (GaussianIsometryLift.lift hJ hY (gram_matId one) (same_one ?_) cY))
    (rightMap_id_right _ _ _ (matScale_canonical _ _ _ _))
  have a := chain (Γ := Γ) (post Y one (adjoint_scale s X m one))
    (rightMap_scale_left (point s) (adjoint X m one) Y one m one)
  exact ipra_chain [read a hz hz,matScale_at _ _ _ _ _ _ hz hz,qmul_congr (.eqRefl _) pair,
    unit,← delta_equal _ _ (.eqRefl _),← matId_at one zero zero hz hz]

theorem of_sign (hX : Γ ⊢[PRAAx] gram X m one ≐ matId one)
    (hY : Γ ⊢[PRAAx] gram Y m one ≐ matId one) (cY : Γ ⊢[PRAAx] canonicalCells Y m one)
    (pair : Γ ⊢[PRAAx] cell (rightMap (adjoint X m one) Y one m one) zero zero ≐ s)
    (h : Γ ⊢[PRAAx] (s ≐ qone) ⋎ (s ≐ qnegative qone)) :
    Γ ⊢[PRAAx] same Y (matScale s X m one) m one := by
  refine of_phase hX hY cY pair ((qmul_congr ?_ (.eqRefl _)).eqTrans (square h))
  ipra_cases h as [pos,neg]
  · exact ipra_chain [point_congr pos,point_one,← pos]
  · exact ipra_chain [point_congr neg,point_negative _,negative_congr point_one,← neg]

#print axioms same_one
#print axioms of_phase
#print axioms of_sign

end LeanProofs.IPRA.Analysis.GaussianSignedGramLift
