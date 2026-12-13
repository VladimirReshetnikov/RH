import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAction

/-! An exact transfer through any integral change of coordinates. Evaluate the two split trace arguments on matrix columns, then use the right-map product twice. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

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

theorem pulled_cell (hd : Γ ⊢[PRAAx] le one D)
    (s : Γ ⊢[PRAAx] shape B N D y)
    (h : Γ ⊢[PRAAx] agrees B T N D r f y)
    (g : Γ ⊢[PRAAx] integral A N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] holds (cell (pull T A N) i j) D
      (SpreadNeighborPairing.pairing (split B zero zero) r f (column A y i) (column A y j)) := by
  have e := SpreadMatrixTrace.read (SpreadMatrixTrace.assoc (adjoint A N N) T A N N N N) hi hj
  unfold pull
  ipra_rw [e.eqSymm,right_map_cell _ _ _ _ _ _ _ hi hj,trace_form B zero zero _ _ _ _ _ _ _ _ s]
    using [subst_holds]
  refine SpreadNeighborIntegralResidue.total scalarBody (body (traceRow B)) N _
    (pairT (data r f (column A y i) y) (pairT D (pairT A j))) D hd ?_
  ipra_enter [ha] with [hd,h,g,s,hi,hj] using [subst_shape,subst_agrees,subst_integral,subst_holds,
    subst_data,subst_column,subst_scalarData,subst_adjoint,subst_rightMap]
  ipra_rw [scalar_body_at,body_at] using [subst_holds]
  exact SpreadNeighborIntegralResidue.multiply hd (column_trace hd s h g hi ha)
    (.andI (SpreadNeighborResidueMatrix.entry g ha hj) (.eqRefl _))

theorem pulled (hd : Γ ⊢[PRAAx] le one D)
    (s : Γ ⊢[PRAAx] shape B N D y)
    (h : Γ ⊢[PRAAx] agrees B T N D r f y)
    (g : Γ ⊢[PRAAx] integral A N) (u : Γ ⊢[PRAAx] inst1 S y ≐ A) :
    Γ ⊢[PRAAx] agrees (acted B S) (pull T A N) N D r f y := by
  unfold agrees row
  ipra_enter [hj,hi] with [hd,s,h,g,u] using [subst_shape,subst_agrees,subst_integral,subst_holds,
    subst_data,subst_pull,subst_cell,subst_inst1]
  ipra_rw [act_gram B S _ _ _ _ _ u] using [subst_holds]
  exact pulled_cell B hd s h g hi hj

#print axioms pulled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
