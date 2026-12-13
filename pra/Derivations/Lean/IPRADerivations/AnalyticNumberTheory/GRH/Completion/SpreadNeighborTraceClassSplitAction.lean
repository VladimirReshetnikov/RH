import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitAppended

/-! Compute the two residue functionals of a new integral basis from those of its ambient basis, by evaluating on the actual columns. -/

set_option autoImplicit false
set_option maxHeartbeats 265000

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

def act : PTm 2 :=
  let z := sndT (var 1)
  let t := column (inst1 S (sndT z)) (sndT z) (var 0)
  inst2 (SpreadNeighborIntegralBasis.coordinate B U) (fstT (var 1)) (pairT (fstT z) t)

def acted : Basis := ⟨B.size,B.modulus,act B B.first S,act B B.second S⟩

theorem act_at (i k l y : PTm n) (u : Γ ⊢[PRAAx] inst1 S y ≐ A) :
    Γ ⊢[PRAAx] inst2 (act B U S) i (pairT k (pairT l y)) ≐
      inst2 (SpreadNeighborIntegralBasis.coordinate B U) k (pairT l (column A y i)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT k (pairT l y)] (act B U S) ≐ _
  simp only [act,subst_inst2,subst_inst1,subst_fstT,subst_sndT,subst_pairT,subst_column,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [fst_pair,snd_pair,u] using [subst_inst2,subst_inst1,subst_column]

theorem act_sum (i j l r y : PTm n) (u : Γ ⊢[PRAAx] inst1 S y ≐ A) :
    Γ ⊢[PRAAx] inst2 (contract (transpose (act B U S)) (act B V S)) i (address r l j y) ≐
      dot (SpreadNeighborIntegralBasis.coordinate B U) (SpreadNeighborIntegralBasis.coordinate B V)
        r (pairT l (column A y j)) (pairT l (column A y i)) := by
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hk] with [u] using [subst_inst1,subst_column]
  refine (summand_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (SpreadNeighborKernel.body_at _ _ _ _ _).eqSymm)
  exact congrMul ((transpose_at _ _ _ _).eqTrans (act_at B U S _ _ _ _ u))
    (act_at B V S _ _ _ _ u)

theorem act_block (i j l r y : PTm n) (u : Γ ⊢[PRAAx] inst1 S y ≐ A) :
    Γ ⊢[PRAAx] inst2 (SpreadNeighborTraceTable.block (acted B S)) i (pairT l (pairT r (pairT j y))) ≐
      term (split B zero zero) r l (column A y i) (column A y j) := by
  unfold term
  ipra_rw [SpreadNeighborTraceTable.block_at] using [subst_dot]
  simp only [split,acted]
  ipra_rw [act_sum B B.first B.second S _ _ _ _ _ u,act_sum B B.second B.first S _ _ _ _ _ u]
    using [subst_dot]
  exact congrAdd (SpreadNeighborIntegralBasis.swap _ _ _ _ _) (.eqRefl _)

theorem act_gram (i j r f y : PTm n) (u : Γ ⊢[PRAAx] inst1 S y ≐ A) :
    Γ ⊢[PRAAx] inst2 (gram (acted B S)) i (data r f j y) ≐
      SpreadNeighborPairing.pairing (split B zero zero) r f (column A y i) (column A y j) := by
  unfold gram data SpreadNeighborPairing.pairing
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [_hl] with [u] using [subst_inst1,subst_column]
  refine (summand_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (SpreadNeighborPairing.body_at _ _ _ _ _).eqSymm)
  have one_at : inst2 (one : PTm 2) (var 0 : PTm (n+1)) zero = one := by simp [inst2,one]
  rw [one_at]
  exact (one_mul _).eqTrans (act_block B S _ _ _ _ _ u)

#print axioms act_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
