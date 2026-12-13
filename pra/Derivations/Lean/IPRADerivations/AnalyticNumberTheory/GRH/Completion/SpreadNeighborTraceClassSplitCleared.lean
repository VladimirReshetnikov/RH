import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitTiled
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitUnscale

/-! Realize an integral trace pairing after a rational change of coordinates. It suffices to exhibit any denominator smaller than the split prime that clears the change matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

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

theorem rational (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hd : Γ ⊢[PRAAx] le one d) (small : Γ ⊢[PRAAx] lt d p)
    (s : Γ ⊢[PRAAx] shape B N (p*p) y)
    (h : Γ ⊢[PRAAx] agrees B T N (p*p) r f y)
    (v : Γ ⊢[PRAAx] integral (pull T A N) N)
    (g : Γ ⊢[PRAAx] integral (scale (signed d zero) A N) N)
    (u : Γ ⊢[PRAAx] inst1 S y ≐ cleared A N d (p*p)) :
    Γ ⊢[PRAAx] agrees (acted B S) (pull T A N) N (p*p) r f y :=
  unscale (acted B S) (two_square hp.andE₁) (coprime_floor hp hd small) v
    (pulled B S (square_bound hp) s h (integral_clear _ g) u)

def transformed : Basis := acted (repeated R B) S

theorem on_tiles (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one d) (small : Γ ⊢[PRAAx] lt d p)
    (s : Γ ⊢[PRAAx] shape B m (p*p) y)
    (h : Γ ⊢[PRAAx] agrees B T m (p*p) zero f y)
    (v : Γ ⊢[PRAAx] integral (pull (tiles T m N) A N) N)
    (g : Γ ⊢[PRAAx] integral (scale (signed d zero) A N) N)
    (u : Γ ⊢[PRAAx] inst1 S y ≐ cleared A N d (p*p))
    (k : Γ ⊢[PRAAx] inst1 R y ≐ N) (e : Γ ⊢[PRAAx] N ≐ m*succ r) :
    Γ ⊢[PRAAx] agrees (transformed R B S) (pull (tiles T m N) A N) N (p*p) r f y := by
  ipra_obtain ⟨dims,metric⟩ := tiled R B hm (square_bound hp) s h k e
  exact rational _ S hp hd small dims metric v g u

#print axioms on_tiles

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
