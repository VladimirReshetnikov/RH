import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCompact
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitBase

/-! At each old-rank admissible destination the first form of the enlarged class has the computed split trace chart. The generator and the source marks need no supplied trace-agreement test. -/

set_option autoImplicit false
set_option maxHeartbeats 245000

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
variable (J : Program) (H : PTm 2)

def compiled := (conductorLattice Y Q).measured.compiled

theorem at_prime_destination (r x t : PTm n) (eq : J.base.forms = (compiled Y Q).generated.forms) :
    let z := pairT (succ r) x
    let w := pairT (succ (succ r)) x
    let y := pairT t w
    let p := inst1 Y.split z
    let D := p*p
    let N := inst1 Y.size w
    let f := inst1 Y.places x
    let Z := targetChart (compiled Y Q) Q J H
    (Γ ⊢[PRAAx] f ≐ phi (inst1 Q x)) →
    (Γ ⊢[PRAAx] Primes.prime p) →
    (Γ ⊢[PRAAx] le two (inst1 Q x)) →
    (Γ ⊢[PRAAx] rem p (progression (inst1 Q x)) ≐ one) →
    (Γ ⊢[PRAAx] ready (compiled Y Q) J H t z) →
    (Γ ⊢[PRAAx] shape Z N D y ⋏
      agrees Z (inst2 J.forms zero (pairT one y)) N D (succ r) f y) := by
  intro z w y p D N f Z degree hp hq ap ok
  ipra_obtain ⟨_rank,_size,primeRead,q',_mat⟩ := at_destination (Γ := Γ) Y Q J H t (succ r) x
  change Γ ⊢[PRAAx] inst1 (oldPrime Y) y ≐ p at primeRead
  have hp' : Γ ⊢[PRAAx] Primes.prime (inst1 (oldPrime Y) y) := by
    ipra_rw [primeRead] using [Fermat.subst_prime]
    exact hp
  have ap' := ap
  ipra_rw [← primeRead] at ap'
  have base := base_chart Y Q (oldPrime Y) (oldQ Q) x y q' degree hp' hq ap'
  ipra_rw [primeRead] at base using [subst_shape,subst_agrees]
  exact compact_chart (compiled Y Q) Q J H r x t eq hp base.andE₁ base.andE₂.andE₁ base.andE₂.andE₂ ok

#print axioms at_prime_destination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
