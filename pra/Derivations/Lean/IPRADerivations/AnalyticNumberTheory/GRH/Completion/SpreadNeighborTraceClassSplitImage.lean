import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCompactPrime

/-! Replace the local trace-agreement test on a marked image by ordinary integrality and denominator bounds on its compact destination. The mark, the integral column test and the local generator conditions are unchanged. -/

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
variable (J : Program) (H : PTm 2)

open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborRankWeights.Program (integralChart)
open SpreadNeighborAtlas (owner live bound)
variable (T₀ : Tables) (W₀ : Matrices)

def complementChart := targetChart (compiled Y Q) Q J H

def reducedImage (i a x : PTm n) :=
  let y := pairT (succ i) x
  let z := pairT i x
  let N := inst1 Y.size y
  let p := inst1 Y.split z
  let t := inst2 T₀.complement a y
  let X := inst2 W₀.map a y
  let f := inst1 Y.places x
  integral X N ⋏
    onColumns T₀.change (SpreadNeighborIntegralBasis.coordinate T₀.basis T₀.basis.first)
      (SpreadNeighborIntegralBasis.coordinate T₀.basis T₀.basis.second)
      p i f N (pairT a y) (pairT t y) X ⋏
    ready (compiled Y Q) J H t z ⋏
    integral (inst2 (J.ordinaryTable (compiled Y Q).generated) (owner a) y) N

theorem agree_rank (i x t : PTm n)
    (eq : J.base.forms = (compiled Y Q).generated.forms)
    (degree : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Y.split (pairT i x)))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (ap : Γ ⊢[PRAAx] rem (inst1 Y.split (pairT i x)) (progression (inst1 Q x)) ≐ one)
    (hi : Γ ⊢[PRAAx] le one i)
    (h : Γ ⊢[PRAAx] ready (compiled Y Q) J H t (pairT i x)) :
    let p := inst1 Y.split (pairT i x)
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] agrees (complementChart Y Q J H) (inst2 J.forms zero (pairT one (pairT t y)))
      (inst1 Y.size y) (p*p) i (inst1 Y.places x) (pairT t y) := by
  dsimp only
  have e := Common.pos_of_one_le hi
  ipra_rw [e] at hp using [Fermat.subst_prime,subst_inst1]
  ipra_rw [e] at ap using [subst_inst1]
  ipra_rw [e] at h using [subst_ready]
  ipra_rw [e] using [subst_agrees,subst_inst1,subst_inst2]
  exact (at_prime_destination Y Q J H (pred i) x t eq degree hp hq ap h).andE₂

theorem image (i a x : PTm n)
    (hi : Γ ⊢[PRAAx] le one i)
    (eq : J.base.forms = (compiled Y Q).generated.forms)
    (forms : T₀.forms = J.forms)
    (chart : T₀.basis = integralChart (complementChart Y Q J H) Y.split Y.size)
    (degree : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Y.split (pairT i x)))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (ap : Γ ⊢[PRAAx] rem (inst1 Y.split (pairT i x)) (progression (inst1 Q x)) ≐ one)
    (h : Γ ⊢[PRAAx] reducedImage Y Q J H T₀ W₀ i a x) :
    Γ ⊢[PRAAx] J.localImage (conductorLattice Y Q).measured T₀ W₀
      (inst1 Y.split (pairT i x)) i a x := by
  ipra_obtain ⟨int,cols,good,src⟩ := h
  refine .andI int (.andI cols (.andI ?_ src))
  rw [forms,chart]
  exact agree_rank Y Q J H i x _ eq degree hp hq ap hi good

#print axioms image

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
