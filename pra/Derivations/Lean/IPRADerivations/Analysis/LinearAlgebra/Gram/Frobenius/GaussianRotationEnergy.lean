import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianEnergyScaling
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianDiagonalRotation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport

/-! # A unit circle action preserves the squared Frobenius norm

Multiplying column j by z^(δ+j) preserves the squared magnitude of
every entry. The input table need not have canonical entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMinorProjection (rotate rotate_at subst_rotate)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalReciprocal (qone subst_qone power)
open GaussianRationalPowerAlgebra (unit_power qmul_commutative)
open GaussianRationalNormSquareTransport (actual_squared_norm)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open SpreadMatrixCompression (energy)
open SpreadProjectedOrbit (square_of_multiple squareScaling squareRow energy_scale_of)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_square (z e : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qmul (point (power z e)) (power z e) ≐ qone :=
  (qmul_commutative _ _).eqTrans ((actual_squared_norm _).eqTrans
    ((RationalGaussianEmbedding.embed_congr (unit_power z e hz)).eqTrans RationalGaussianEmbedding.embed_one))

theorem rotate_energy (Y N M δ z : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] energy (rotate Y N M δ z) M N ≐ energy Y M N := by
  refine (energy_scale_of _ Y M N qone ?_).eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_one_right _ (sum_canonical _ _ _)))
  unfold squareScaling squareRow
  ipra_enter [hi,hj] with [hz] using
    [subst_rotate,subst_qnormSq,subst_fraction,subst_cell,subst_qmul,subst_point,subst_qone]
  ipra_scope [i,j] sh Δ shifting [Y,δ,z]
  exact square_of_multiple (rotate_at Y' δ' z' hi hj) (unit_square z' (δ'+j) hz)

#print axioms unit_square
#print axioms rotate_energy

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
