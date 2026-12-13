import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAppended

/-! Turn a denominator d into a clearing factor congruent to 1 modulo D. No smallness of the entries or of the resulting product is required. -/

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

def unitLift (d D : PTm n) := d * SpreadNeighborNormalize.inverse d D
def cleared (A N d D : PTm n) := scale (signed (unitLift d D) zero) A N

ipra_subst unitLift [subst_inverse]
ipra_subst cleared [subst_scale,subst_signed,subst_unitLift]

theorem coprime_floor (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] lt d p) : Γ ⊢[PRAAx] gcd d (p*p) ≐ one := by
  refine cop_square hp hd (.impI ?_)
  exact (Order.ne_symm (Common.ne_of_lt hd.wk)).impE
    ((Euler.rem_small hp.andE₁.wk small.wk).eqSymm.eqTrans Prf.hyp0)

theorem twice_scaled (A N T c : PTm n) :
    Γ ⊢[PRAAx] scaled (pull T (scale (signed c zero) A N) N) (pull T A N)
      (signed (c*c) zero) N := by
  let U := adjoint A N N
  have e := times (Γ := Γ) (rightMap T (scale (signed c zero) A N) N N N)
    (adjoint_scales c zero A N)
  have g := after (Γ := Γ) U (after T (scales (signed c zero) A N))
  unfold U at g
  unfold pull
  ipra_enter [hi,hj] with [e,g] using [subst_scaled,subst_scale,subst_adjoint,subst_signed,
    subst_rightMap,subst_cell,subst_qmul]
  refine (SpreadNeighborTraceScale.entry e hi hj).eqTrans ((qmul_congr (.eqRefl _)
    (SpreadNeighborTraceScale.entry g hi hj)).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans ?_))
  exact qmul_congr ((signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring))) (.eqRefl _)

theorem integral_clear (D : PTm n) (h : Γ ⊢[PRAAx] integral (scale (signed d zero) A N) N) :
    Γ ⊢[PRAAx] integral (cleared A N d D) N := by
  refine integral_scaled (s := signed (SpreadNeighborNormalize.inverse d D) zero) ?_ (integer_signed _ _) h
  unfold cleared
  ipra_enter [hi,hj] using [subst_scale,subst_unitLift,subst_inverse,subst_cell,subst_signed,subst_qmul]
  refine (scale_at _ _ hi hj).eqTrans (Prf.eqTrans ?_ (qmul_congr (.eqRefl _)
    (scale_at _ _ hi hj)).eqSymm)
  refine Prf.eqTrans ?_ (qmul_associative _ _ _)
  refine qmul_congr ((signed_mul _ _ _ _).eqTrans (signed_congr ?_)).eqSymm (.eqRefl _)
  unfold unitLift
  ipra_ring

#print axioms integral_clear
#print axioms twice_scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
