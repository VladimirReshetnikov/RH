import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCleared
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitStage

/-! Eliminate the ordinary representative chart hypothesis for Gram matrices generated from the reference. Test integrality of the generated form and use any denominator clearing the representative matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open Totient (phi)
open SpreadNeighborLinear (contract contract_at summand summand_at)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborIntegralBasis (Basis shape data subst_data)
open SpreadNeighborTraceTable (gram address subst_address)
open SpreadNeighborTraceProducts (agrees row subst_agrees)
open SpreadNeighborIntegralResidue (holds subst_holds)

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborPadding (flag_off)
variable (R M : PTm 1) (B C : Basis) (U V W Z : PTm 2)
variable {r a b m f t : PTm n}

open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode recode_eq recode_canonical)
open SourceCoefficientReductionSignedScalar (signed signed_zero subst_signed)
open SpreadNeighborAssembledForm (append subst_append)
open SpreadNeighborDiscriminantMatrix (scale scales scale_at subst_scale)
open SpreadNeighborClearing (reciprocal)
open SpreadNeighborReciprocalScale (cell_recovered subst_reciprocal)
open SpreadNeighborTraceProducts (basis_pair)
variable {D T L K N c : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborCyclotomic (conductorLattice form subst_form powerBasis subst_powerBasis)
open SpreadNeighborKronecker (kron subst_kron)
variable (Y : Family) (Q : PTm 1)

open SpreadNeighborRepeatedTrace (tiles tile subst_tiles subst_tile)
open SpreadNeighborIntegralBasis (subst_shape)

open SpreadNeighborIntegralBasis (traceRow trace_form split)
open SpreadNeighborIntegral (column subst_column integral subst_integral)
open SpreadNeighborPairing (term pairing subst_pairing)
open SpreadNeighborKernel (dot subst_dot)
open SpreadNeighborResidueMatrix (linear entry body body_at)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadNeighborTraceProducts (column_trace)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
variable (S : PTm 1) {A : PTm n}

open SpreadNeighborNormalize (inverse subst_inverse two_square)
open SpreadNeighborDiscriminantMatrix (adjoint_scales integral_scaled)
open SpreadNeighborDiscriminantScalar (integer_signed)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborTraceScale (scaled subst_scaled times after)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open SourceCoefficientReductionSignedScalar (signed_mul signed_congr)
variable {d : PTm n}

open SpreadNeighborBasisVolume (matrix subst_matrix)


def change (t z : PTm n) := matrix (inst2 Y.bases t z)

def admissible (t z d : PTm n) :=
  let M := inst1 Y.size z
  integral (inst2 Y.generated.ordinary zero (pairT t z)) M ⋏
    integral (scale (signed d zero) (change Y t z) M) M

ipra_subst change [subst_matrix,subst_inst2]
ipra_subst admissible [subst_change,subst_signed,subst_integral,subst_inst1,subst_inst2,subst_scale]

theorem generated (x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one (Y.width x)) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] lt d p)
    (s : Γ ⊢[PRAAx] shape B (Y.width x) (p*p) y)
    (h : Γ ⊢[PRAAx] agrees B (inst2 Y.reference zero x) (Y.width x) (p*p) zero (inst1 Y.places x) y)
    (v : Γ ⊢[PRAAx] admissible Y t (pairT (succ r) x) d)
    (u : Γ ⊢[PRAAx] inst1 S y ≐ cleared (change Y t (pairT (succ r) x))
      (inst1 Y.size (pairT (succ r) x)) d (p*p))
    (k : Γ ⊢[PRAAx] inst1 R y ≐ inst1 Y.size (pairT (succ r) x)) :
    let z := pairT (succ r) x
    Γ ⊢[PRAAx] agrees (transformed R B S) (inst2 Y.generated.ordinary zero (pairT t z))
      (inst1 Y.size z) (p*p) r (inst1 Y.places x) y := by
  dsimp only
  have g := v.andE₁
  ipra_rw [Y.generated_at] at g using [subst_integral]
  ipra_rw [Y.generated_at] using [subst_agrees]
  exact on_tiles R B S hp hm hd small s h g v.andE₂ u k (Y.size_at _ _)

#print axioms generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
