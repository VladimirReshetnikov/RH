import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceUnitEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTraceDiagonal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.EvalTactics

/-! # The Hilbert–Schmidt norm from the images of the algebra units

Use one column per block column, including for rectangular operators.
The identity needs a nonsingular trace pairing. It needs no positivity,
integrality or field assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE subst_rationalEq)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockSchur (subst_blk)
open RationalBlockTrace (trace_block_sum)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum subst_sum term subst_term sum_monotone termwiseLE)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalMetricTraceInequalities (hsNormSq)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSignedInteger (natCode subst_natCode natCode_multiply)
open RationalStarAlgebraTraceForm (isStarAlg subst_isStarAlg stdCol subst_stdCol basisTraceGram
  subst_basisTraceGram blockMetric subst_blockMetric)
open RationalSumConstants (constantBody term_constant sum_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C A u v h N : PTm n}

private def energyData (H A u v h : PTm n) := pairT (pairT H A) (pairT (pairT u v) h)

private def energyBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  unitEnergy (fstT x) (sndT x) (fstT (fstT y)) (sndT (fstT y)) (sndT y) (var 0)

def unitEnergySum (H A u v h : PTm n) := sum energyBody v (energyData H A u v h)

def unitEnergyBound (H A u v h N : PTm n) :=
  let s := fun r : PTm n => Syn.shift r
  Fm.all (lt (var 0) (s v) ⟶
    rationalLE (unitEnergy (s H) (s A) (s u) (s v) (s h) (var 0)) (natCode (s N)))

ipra_subst energyData [subst_pairT]
ipra_subst unitEnergySum [subst_sum,subst_energyData]
ipra_subst unitEnergyBound [subst_rationalLE,subst_unitEnergy,subst_natCode]

private theorem energy_term (H A u v h j : PTm n) :
    Γ ⊢[PRAAx] term energyBody j (energyData H A u v h) ≐ unitEnergy H A u v h j := by
  unfold term
  ipra_eval! [energyBody,energyData,subst_unitEnergy]

theorem hsNormSq_unit_columns (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] hsNormSq (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h) ≐
      unitEnergySum H A u v h := by
  intro H
  let G := gramOp (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h)
  refine trace_block_sum energyBody (energyData H A u v h) G v h ?_
  unfold G H
  ipra_enter [hj] with [star,hh,unit,nz,reg] using [subst_isStarAlg,subst_matEq,subst_stdCol,
    subst_nonzero,subst_determinant,subst_basisTraceGram,subst_isBlockAlgMat,subst_rationalEq,
    subst_matTrace,subst_blk,subst_gramOp,subst_blockMetric,subst_term,subst_energyData]
  exact rationalEq_trans (gram_trace_at_unit star hh unit nz reg hj)
    (rationalEq_of_eq (energy_term _ _ _ _ _ _).eqSymm)

theorem unitEnergySum_le {H : PTm n} (cols : Γ ⊢[PRAAx] unitEnergyBound H A u v h N) :
    Γ ⊢[PRAAx] rationalLE (unitEnergySum H A u v h) (natCode (v*N)) := by
  have count : Γ ⊢[PRAAx] sum constantBody v (natCode N) ≐ natCode (v*N) :=
    ipra_chain [sum_constant v (natCode N) (normalize_well_formed _ _ (le_refl one)),
      multiply_commutative _ _, natCode_multiply v N]
  refine rationalLE_congr (.eqRefl _) count
    (sum_monotone energyBody constantBody v (energyData H A u v h) (natCode N) ?_)
  unfold termwiseLE
  ipra_enter [hj] using [subst_term,subst_energyData,subst_natCode,subst_rationalLE]
  rw [term_constant]
  exact rationalLE_congr (energy_term _ _ _ _ _ _).eqSymm (.eqRefl _) (cols.allOpen.wk.impE hj)

theorem hsNormSq_le_of_unit_columns (star : Γ ⊢[PRAAx] isStarAlg E a C h)
    (hh : Γ ⊢[PRAAx] le one h) (unit : Γ ⊢[PRAAx] matEq a (stdCol h zero) h one)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (basisTraceGram E C h) h))
    (reg : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (cols : Γ ⊢[PRAAx] unitEnergyBound (basisTraceGram E C h) A u v h N) :
    let H := basisTraceGram E C h
    Γ ⊢[PRAAx] rationalLE (hsNormSq (blockMetric H u h) (blockMetric H v h) A (u*h) (v*h))
      (natCode (v*N)) :=
  rationalLE_congr (hsNormSq_unit_columns star hh unit nz reg).eqSymm (.eqRefl _)
    (unitEnergySum_le cols)

#print axioms hsNormSq_unit_columns
#print axioms unitEnergySum_le
#print axioms hsNormSq_le_of_unit_columns

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
