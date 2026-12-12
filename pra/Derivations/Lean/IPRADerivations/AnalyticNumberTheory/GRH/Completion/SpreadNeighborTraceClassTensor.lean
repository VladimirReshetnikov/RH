import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassKroneckerGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassBinaryBlock

/-! Install the trace reference T_K ⊗ C for arbitrary cyclotomic
length. The higher trace coefficients may have more complicated
mixed entries, so retain their original programs literally. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalMatrixFiniteSums (scalarData scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborRepeatedColumns (offset_lt)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)
variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborOrdinaryBlock (block primal subst_block subst_primal block_gram)
open SpreadNeighborCoefficientCount (block_integral)
open SpreadNeighborIntegral (integral subst_integral)

def reference (Z : Family) (C : PTm 1) (j x : PTm n) :=
  let f := inst1 Z.places x
  sel (eqb j zero) (kron block (inst1 C x) two f two f) (inst2 Z.reference j x)

ipra_subst reference [sel,subst_kron,subst_block]

def tensor (Z : Family) (C : PTm 1) : Family :=
  {Z with reference := reference Z C (var 0) (var 1)}

def frame (Z : Family) (H b : PTm 1) : PTm 1 :=
  kron primal H (succ two) b two Z.places

def height (b : PTm 1) := b*succ two

theorem reference_at (Z : Family) (C : PTm 1) (j x : PTm n) :
    inst2 (tensor Z C).reference j x = reference Z C j x := by
  change Syn.subst ![j,x] (reference Z C (var 0) (var 1)) = _
  simp [subst_reference]

theorem higher (Z : Family) (C : PTm 1) (j x : PTm n) (h : Γ ⊢[PRAAx] neg (j ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (tensor Z C).reference j x ≐ inst2 Z.reference j x := by
  rw [reference_at]
  exact sel_zero (eqb_of_ne h)

theorem leading (Z : Family) (C : PTm 1) (x : PTm n) :
    let f := inst1 Z.places x
    Γ ⊢[PRAAx] inst2 (tensor Z C).reference zero x ≐ kron block (inst1 C x) two f two f := by
  rw [reference_at]
  exact sel_one (eqb_of_eq (.eqRefl zero))

theorem tensor_width (Z : Family) (C : PTm 1) (x : PTm n) :
    Γ ⊢[PRAAx] (tensor Z C).width x ≐ inst1 Z.places x*two :=
  mul_comm _ _

theorem tensor_integral (Z : Family) (C : PTm 1) (x : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (u : Γ ⊢[PRAAx] integral (inst1 C x) (inst1 Z.places x)) :
    Γ ⊢[PRAAx] integral (inst2 (tensor Z C).reference zero x) ((tensor Z C).width x) := by
  ipra_rw [leading,tensor_width] using [subst_integral]
  exact integers hf block_integral u

theorem tensor_gram (Z : Family) (C H b : PTm 1) (x : PTm n) (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (u : Γ ⊢[PRAAx] same (inst1 C x) (gram (inst1 H x) (inst1 b x) (inst1 Z.places x))
      (inst1 Z.places x) (inst1 Z.places x)) :
    let Y := tensor Z C
    let r := Y.width x
    Γ ⊢[PRAAx] same (inst2 Y.reference zero x) (gram (inst1 (frame Z H b) x) (inst1 (height b) x) r) r r := by
  dsimp only
  ipra_rw [leading,tensor_width] using [subst_same,subst_gram]
  have g : inst1 (frame Z H b) x =
      kron primal (inst1 H x) (succ two) (inst1 b x) two (inst1 Z.places x) := by
    simp [frame,inst1,subst_kron,subst_primal]
  have h : inst1 (height b) x = inst1 b x*succ two := by simp [height,inst1]
  rw [g,h]
  exact factor hf block_gram u

#print axioms higher
#print axioms tensor_integral
#print axioms tensor_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborKronecker
