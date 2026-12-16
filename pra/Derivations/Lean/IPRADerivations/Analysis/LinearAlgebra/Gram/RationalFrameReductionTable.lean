import IPRADerivations.Foundations.FiniteKeyLookup
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueReduction

/-! # Recover reduced matrices by a finite lookup in a fixed context -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalMetricPairing (difference_of_common_reduction)

variable {R S Z t E : PTm n}

open LeanProofs.IPRA.Foundations.FiniteKeyLookup (lookup subst_lookup hit)
open RationalLatticeBox (rectKey subst_rectKey)

namespace ReductionTable

structure Programs where
  size : PTm 1
  key : PTm 2
  matrix : PTm 2

variable {P : Programs} {ctx i a : PTm n}

def decoder (P : Programs) : PTm 2 :=
  inst2 P.matrix (lookup P.key (inst1 P.size (var 1)) (var 1) (var 0)) (var 1)

def agrees (P : Programs) (ctx q i : PTm n) :=
  Fm.all (lt (var 0) (inst1 P.size (Syn.shift ctx)) ⟶
    inst2 P.key (var 0) (Syn.shift ctx) ≐ inst2 P.key (Syn.shift i) (Syn.shift ctx) ⟶
    matEq (inst2 P.matrix (Syn.shift i) (Syn.shift ctx)) (inst2 P.matrix (var 0) (Syn.shift ctx))
      (Syn.shift q) (Syn.shift q))

ipra_subst agrees [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_inst2,subst_matEq]

theorem decoder_at (P : Programs) (a ctx : PTm n) :
    Γ ⊢[PRAAx] inst2 (decoder P) a ctx ≐
      inst2 P.matrix (lookup P.key (inst1 P.size ctx) ctx a) ctx := by
  ipra_eval [decoder,subst_lookup,subst_inst1,subst_inst2]

theorem read (hi : Γ ⊢[PRAAx] lt i (inst1 P.size ctx))
    (same : Γ ⊢[PRAAx] agrees P ctx q i)
    (key : Γ ⊢[PRAAx] inst2 P.key i ctx ≐ a) :
    Γ ⊢[PRAAx] matEq (inst2 P.matrix i ctx) (inst2 (decoder P) a ctx) q q := by
  have h := hit hi key
  have e := h.andE₂.eqTrans key.eqSymm
  refine matEq_trans ?_ (matEq_of_eq (M := q) (N := q) (decoder_at P a ctx).eqSymm)
  ipra_elim same at lookup P.key (inst1 P.size ctx) ctx a with [h.andE₁,e] using
    [agrees,subst_inst1,subst_inst2,subst_matEq]

theorem reduced (hi : Γ ⊢[PRAAx] lt i (inst1 P.size ctx))
    (same : Γ ⊢[PRAAx] agrees P ctx q i)
    (row : Γ ⊢[PRAAx] matEq R (inst2 P.matrix i ctx) q q)
    (int : Γ ⊢[PRAAx] integerMatrix R q)
    (key : Γ ⊢[PRAAx] inst2 P.key i ctx ≐ rectKey (matMul R Z q q t) q t M) :
    Γ ⊢[PRAAx] reducedAt (decoder P) ctx R Z M q t :=
  .andI int (matEq_trans row (read hi same key))

#print axioms reduced

end ReductionTable

end LeanProofs.IPRA.Analysis.RationalSplitColumn
