import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicPrimitiveCramer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative

/-! The literal cyclotomic primitive phase Vandermonde has a certified
two-sided inverse with an entry cap independent of observation precision. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveInverse

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCharacteristicFactorBounds (entryBounds rowBounds subst_entryBounds)
open GaussianRationalFiberVandermonde (W W_shape)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalRowIndependence (transpose transpose_shape)
open GaussianRationalSquareInverse (table subst_table inverse_bound_at)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open GaussianScalarIdentityDeterminant (identityEntries subst_identityEntries)
open TerminalVacuumCyclotomicPairSeparation (clock denominator denominator_positive)
open TerminalVacuumCyclotomicPrimitiveCramer (matrixCap inverseCap coefficientCap)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes nodes_length separation_at)
open GaussianApproximateDeterminantConjugation (reciprocalBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (p P : PTm n) := W (nodes p P) (phi P)
def inverse (p P : PTm n) := table (matrix p P) (phi P)
def entryCap (P : PTm n) := coefficientCap P one

private theorem bounds_of_data (A m B U : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (caps : Γ ⊢[PRAAx] entryBounds A m B) (recip : Γ ⊢[PRAAx] reciprocalBound A m U)
    (id : Γ ⊢[PRAAx] identityEntries (matrixProduct A (table A m) m) m) :
    Γ ⊢[PRAAx] entryBounds (table A m) m (GaussianScalarCramerBound.cost m B one U) := by
  have facts := recip.andE₁
  have reciprocal := recip.andE₂
  unfold entryBounds rowBounds
  ipra_enter [hi,hj] with [hB,caps,facts,reciprocal,id] using [subst_table,subst_entryBounds,subst_identityEntries,
    subst_matrixProduct,subst_scalarDet,GaussianScalarCramerBound.subst_cost,GaussianRationalReciprocal.subst_normNumerator,
    GaussianRationalReciprocal.subst_reciprocal,one]
  ipra_scope [i,j] sh Δ
  exact inverse_bound_at (sh A) (table (sh A) (sh m)) (sh m) (sh B) (sh U) i j
    hB caps (.andI facts reciprocal) id hi hj

/-- All inverse requirements for the actual primitive embedding come
from its positive, separated phase observations. -/
theorem certified (p P : PTm n) (hP : Γ ⊢[PRAAx] le one P) (late : Γ ⊢[PRAAx] le (clock P) p) :
    Γ ⊢[PRAAx] identityEntries (matrixProduct (inverse p P) (matrix p P) (phi P)) (phi P) ⋏
      identityEntries (matrixProduct (matrix p P) (inverse p P) (phi P)) (phi P) ⋏
      entryBounds (inverse p P) (phi P) (entryCap P) := by
  let L := nodes p P
  let m := phi P
  let A := matrix p P
  have recv : Γ ⊢[PRAAx] reciprocalBound A m (inverseCap P) :=
    GaussianVandermondeSeparationReciprocal.reciprocal_of_separated_roots L m (denominator P)
      (nodes_length p P) (denominator_positive P hP) (separation_at p P hP late)
  have hA : Γ ⊢[PRAAx] GaussianRationalRowElimination.shape A m m := W_shape L m
  have ne := GaussianRationalRootLogDerivative.nonzero_of_norm_positive (scalarDet A m) recv.andE₁
  have rank := full_rank_of_nonzero A m hA ne
  have neT : Γ ⊢[PRAAx] neg (scalarDet (transpose A m m) m ≐ GaussianRationalHorner.qzero) :=
    .impI (ne.wk.impE ((GaussianScalarDeterminantTranspose.scalar_det_transpose A m).eqSymm.eqTrans Prf.hyp0))
  have rt := full_rank_of_nonzero (transpose A m m) m (transpose_shape A m m) neT
  have right := GaussianRationalSquareInverse.right_identity A m rt
  have left := GaussianRationalSquareInverse.left_identity A m hA rank rt
  have cap := bounds_of_data A m (matrixCap P one) (inverseCap P) (le_add_left _ _)
    (TerminalVacuumCyclotomicPrimitiveCramer.matrix_bound p P one hP) recv right
  exact .andI left (.andI right cap)

#print axioms certified

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPrimitiveInverse
