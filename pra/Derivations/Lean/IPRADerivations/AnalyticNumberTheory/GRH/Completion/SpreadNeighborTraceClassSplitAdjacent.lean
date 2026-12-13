import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGenerated
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAppended

/-! Compute the chart on the next enlarged representative from one reference chart, arbitrary rank, and admissibility of the old basis. This lemma does not require the class index as input to the reference chart. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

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

def adjacent := adjoin R M (transformed M B S) B

theorem adjacent_at (x t : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one (Y.width x)) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] lt d p)
    (s : Γ ⊢[PRAAx] shape B (Y.width x) (p*p) y)
    (h : Γ ⊢[PRAAx] agrees B (inst2 Y.reference zero x) (Y.width x) (p*p) zero (inst1 Y.places x) y)
    (v : Γ ⊢[PRAAx] admissible Y t (pairT (succ r) x) d)
    (u : Γ ⊢[PRAAx] inst1 S y ≐ cleared (change Y t (pairT (succ r) x))
      (inst1 Y.size (pairT (succ r) x)) d (p*p))
    (k : Γ ⊢[PRAAx] inst1 M y ≐ inst1 Y.size (pairT (succ r) x))
    (e : Γ ⊢[PRAAx] inst1 R y ≐ succ r) :
    let w := pairT (succ (succ r)) x
    let N := inst1 Y.size w
    Γ ⊢[PRAAx] shape (adjacent R M B S) N (p*p) y ⋏
      agrees (adjacent R M B S) (inst2 Y.generated.forms zero (pairT one (pairT t w)))
        N (p*p) (succ r) (inst1 Y.places x) y := by
  dsimp only
  have g := generated M B Y S x t hp hm hd small s h v u k
  have size := Y.size_step (Γ := Γ) (succ r) x
  refine .andI (adjoin_shape R M _ B k size s) ?_
  ipra_rw [Y.generated.split_at] using [subst_agrees]
  unfold Family.enlarged
  rw [Family.adjust_at]
  ipra_rw [snd_pair] using [subst_agrees,subst_append,subst_inst2]
  exact appended R M _ B e k (Y.generated.price_positive _) (square_bound hp) size g h

#print axioms adjacent_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
