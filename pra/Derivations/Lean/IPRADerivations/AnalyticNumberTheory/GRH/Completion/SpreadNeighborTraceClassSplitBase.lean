import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGenerated

/-! The rank-one split evaluations realize the literal conductor reference at any auxiliary payload carrying the same conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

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
open SpreadNeighborTraceFamily.Family (subst_width)

open CenteredGeometricPrimeModelGuard (totient_positive)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (previous previous_at subst_reprAt)
variable (P Q' : PTm 1)

theorem base_chart (x y : PTm n)
    (q' : Γ ⊢[PRAAx] inst1 Q' y ≐ inst1 Q x)
    (degree : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 P y))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (ap : Γ ⊢[PRAAx] rem (inst1 P y) (progression (inst1 Q x)) ≐ one) :
    let D := inst1 P y*inst1 P y
    let T := inst2 (conductorLattice Y Q).reference zero x
    Γ ⊢[PRAAx] le one (Y.width x) ⋏ shape (basis P Q') (Y.width x) D y ⋏
      agrees (basis P Q') T (Y.width x) D zero (inst1 Y.places x) y := by
  dsimp only
  have eq : Γ ⊢[PRAAx] Y.width x ≐ width (inst1 Q x) :=
    (congrMul (.eqRefl two) degree).eqTrans (mul_comm _ _)
  have pos := totient_positive _ (le_trans Common.one_le_two hq)
  refine .andI (le_congr (.eqRefl one) eq.eqSymm ?_) ?_
  · unfold width
    ipra_le! with [pos]
  ipra_rw [read_reference Y Q x degree,eq,degree,← q']
    using [subst_shape,subst_agrees,subst_reference,subst_width,phi]
  ipra_rw [← q'] at ap using [subst_progression]
  exact .andI (basis_shape _ _ _) (agrees_at P Q' y hp (le_congr (.eqRefl _) q'.eqSymm hq) ap)

#print axioms base_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
