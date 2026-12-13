import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitImage

/-! At every live mark the installed complement chart derives the full local image from the reduced column and integrality tests. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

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

variable (seed : PTm 1) (F G : PTm 2) (E : PTm 1)

def equipped := (J.withFamily (compiled Y Q).generated).sized seed

def reducedMaps (i x : PTm n) :=
  let B := equipped Y Q J seed
  let y := pairT (succ i) x
  let z := pairT i x
  let T := B.connect.install.finalTables
  Fm.all (lt (var 0) (bound T.atlas (Syn.shift y)) ⟶ live T.atlas (var 0) (Syn.shift y) ⟶
    B.markedMap T.matrices F G E (var 0) (Syn.shift z) (Syn.shift y) ⋏
    reducedImage Y Q B H T (B.chosenMaps F G E) (Syn.shift i) (var 0) (Syn.shift x))

def equippedChart := complementChart Y Q (equipped Y Q J seed) H

theorem maps (i x : PTm n)
    (chart : J.base.basis = integralChart (equippedChart Y Q J H seed) Y.split Y.size)
    (hi : Γ ⊢[PRAAx] le one i)
    (degree : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 Y.split (pairT i x)))
    (hq : Γ ⊢[PRAAx] le two (inst1 Q x))
    (ap : Γ ⊢[PRAAx] rem (inst1 Y.split (pairT i x)) (progression (inst1 Q x)) ≐ one)
    (h : Γ ⊢[PRAAx] reducedMaps Y Q J H seed F G E i x) :
    Γ ⊢[PRAAx] J.localMaps (conductorLattice Y Q).measured seed F G E i x := by
  let B := equipped Y Q J seed
  let T := B.connect.install.finalTables
  have e : T.basis = integralChart (complementChart Y Q B H) Y.split Y.size := chart
  have v : T.forms = B.forms := rfl
  have z : B.base.forms = (compiled Y Q).generated.forms := rfl
  ipra_enter [hb,hl] with [hi,degree,hp,hq,ap] using [phi,Fermat.subst_prime,
    subst_inst1,subst_progression,SpreadNeighborAtlas.subst_bound,SpreadNeighborAtlas.subst_live]
  have g := h.allOpen
  simp only [Syn.shift,subst_pairT,PTm.subst_succ] at g
  have u := (g.wk.wk.impE hb).impE hl
  exact .andI u.andE₁ (image Y Q B H T (B.chosenMaps F G E) _ _ _ hi z v e degree hp hq ap u.andE₂)

#print axioms maps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
