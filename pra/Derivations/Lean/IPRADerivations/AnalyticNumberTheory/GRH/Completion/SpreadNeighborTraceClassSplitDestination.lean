import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitGenerated

/-! Use the destination index and the enlarged stage as one chart address. The old representative is selected in the quotient at the preceding stage, which can have a different class list. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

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

def prior : PTm 1 := inst1 previous (sndT (var 0))
def oldRank : PTm 1 := fstT prior
def oldSize : PTm 1 := inst1 Y.size prior
def oldPrime : PTm 1 := inst1 Y.split prior
def oldQ : PTm 1 := inst1 Q (sndT prior)
def oldName : PTm 1 := J.reprAt (fstT (var 0)) prior

def oldBasis : PTm 1 :=
  cleared (change Y (oldName J) prior) (oldSize Y) (inst2 H (oldName J) prior)
    (oldPrime Y*oldPrime Y)

theorem prior_at (t i x : PTm n) :
    Γ ⊢[PRAAx] inst1 prior (pairT t (pairT (succ i) x)) ≐ pairT i x := by
  change Γ ⊢[PRAAx] Syn.subst ![pairT t (pairT (succ i) x)] prior ≐ _
  simp only [prior,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair,previous_at] using [subst_inst1]

private theorem read_equal (G : PTm 1) (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] inst1 G x ≐ inst1 G y := by ipra_rw [e] using [subst_inst1]

theorem at_destination (t i x : PTm n) :
    let y := pairT t (pairT (succ i) x)
    let z := pairT i x
    let p := inst1 Y.split z
    let j := J.reprAt t z
    let N := inst1 Y.size z
    Γ ⊢[PRAAx] (inst1 oldRank y ≐ i) ⋏ (inst1 (oldSize Y) y ≐ N) ⋏
      (inst1 (oldPrime Y) y ≐ p) ⋏ (inst1 (oldQ Q) y ≐ inst1 Q x) ⋏
      (inst1 (oldBasis Y J H) y ≐ cleared (change Y j z) N (inst2 H j z) (p*p)) := by
  intro y z p j N
  have priorEq := prior_at (Γ := Γ) t i x
  have nameEq : Γ ⊢[PRAAx] inst1 (oldName J) y ≐ j := by
    change Γ ⊢[PRAAx] Syn.subst ![y] (oldName J) ≐ _
    simp only [oldName,subst_reprAt,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
    exact (show Γ ⊢[PRAAx] J.reprAt (fstT y) (inst1 prior y) ≐ j by
      unfold y j z
      ipra_rw [fst_pair,priorEq] using [subst_reprAt])
  have sizeEq : Γ ⊢[PRAAx] inst1 (oldSize Y) y ≐ N := by
    change Γ ⊢[PRAAx] Syn.subst ![y] (oldSize Y) ≐ _
    rw [oldSize,subst_inst1]
    exact read_equal _ priorEq
  have primeEq : Γ ⊢[PRAAx] inst1 (oldPrime Y) y ≐ p := by
    change Γ ⊢[PRAAx] Syn.subst ![y] (oldPrime Y) ≐ _
    rw [oldPrime,subst_inst1]
    exact read_equal _ priorEq
  refine .andI ?_ (.andI sizeEq (.andI primeEq (.andI ?_ ?_)))
  · unfold oldRank inst1
    rw [subst_fstT]
    exact (congrFst priorEq).eqTrans (fst_pair _ _)
  · change Γ ⊢[PRAAx] Syn.subst ![y] (oldQ Q) ≐ _
    rw [oldQ,subst_inst1,subst_sndT]
    exact read_equal Q ((congrSnd priorEq).eqTrans (snd_pair _ _))
  · change Γ ⊢[PRAAx] Syn.subst ![y] (oldBasis Y J H) ≐ _
    simp only [oldBasis,subst_cleared,subst_change,subst_inst2,PTm.subst_mul]
    change Γ ⊢[PRAAx] cleared (change Y (inst1 (oldName J) y) (inst1 prior y))
      (inst1 (oldSize Y) y) (inst2 H (inst1 (oldName J) y) (inst1 prior y))
      (inst1 (oldPrime Y) y*inst1 (oldPrime Y) y) ≐ _
    change Γ ⊢[PRAAx] inst1 prior y ≐ z at priorEq
    ipra_rw [nameEq,priorEq,sizeEq,primeEq] using [subst_cleared,subst_change,subst_inst2]

#print axioms at_destination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
