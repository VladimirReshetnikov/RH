import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitClear

/-! The residue chart for a cleared change of basis also reads the original integral form. The scalar multiplying the rational change of coordinates represents one modulo the chart modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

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

theorem unit_holds (hd : Γ ⊢[PRAAx] le two D) (hu : Γ ⊢[PRAAx] gcd d D ≐ one) :
    Γ ⊢[PRAAx] holds (signed (unitLift d D*unitLift d D) zero) D one := by
  have e := PowerResidue.inv_spec hd hu
  exact .andI (integer_signed _ _) ((congrAp2 remF (SpreadNeighborLiftMatrix.nat_residue _ _) (.eqRefl _)).eqTrans
    ((rem_mul_congr (Common.pos_of_two_le hd) e e).eqTrans (congrAp2 remF (one_mul _) (.eqRefl _))))

theorem unscale_cell {u z : PTm n} (hd : Γ ⊢[PRAAx] le two D)
    (u1 : Γ ⊢[PRAAx] holds (signed (unitLift d D*unitLift d D) zero) D one) (hx : Γ ⊢[PRAAx] integer x)
    (e : Γ ⊢[PRAAx] u ≐ qmul (signed (unitLift d D*unitLift d D) zero) x)
    (h : Γ ⊢[PRAAx] holds u D z) : Γ ⊢[PRAAx] holds x D z := by
  have a := SpreadNeighborIntegralResidue.multiply (s := SpreadNeighborScalar.residue x D)
    (le_trans Common.one_le_two hd) u1 (.andI hx (.eqRefl _))
  ipra_rw [← e,one_mul] at a using [subst_holds]
  exact .andI hx (a.andE₂.eqSymm.eqTrans h.andE₂)

theorem unscale (hd : Γ ⊢[PRAAx] le two D) (hu : Γ ⊢[PRAAx] gcd d D ≐ one)
    (v : Γ ⊢[PRAAx] integral (pull T A N) N)
    (g : Γ ⊢[PRAAx] agrees B (pull T (cleared A N d D) N) N D r f y) :
    Γ ⊢[PRAAx] agrees B (pull T A N) N D r f y := by
  have s := twice_scaled (Γ := Γ) A N T (unitLift d D)
  have uu := unit_holds hd hu
  unfold cleared at g
  unfold agrees row
  ipra_enter [hj,hi] with [hd,uu,v,g,s] using [subst_agrees,subst_scaled,subst_pull,subst_scale,
    subst_signed,subst_cell,subst_data,subst_unitLift,subst_holds,subst_integral]
  exact unscale_cell hd uu (SpreadNeighborResidueMatrix.entry v hi hj) (SpreadNeighborTraceScale.entry s hi hj) (basis_pair g hj hi)

#print axioms unscale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
