import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMass
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Normalizing a class function on packed matrices

Read the function on the matrix represented by a tuple rank.
Divide by the group order to cancel the multiplicity of the
regular trace. Cyclic symmetry on units suffices for centrality. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (centralUnits subst_centralUnits centralUnits_at)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (divide subst_divide divide_rationalEq_congr rationalEq_of_eq rationalEq_refl)
open RationalNaturalScaling (nat_nonzero)
open RationalTranslatedRank (central centralRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm 2} {p m x i j : PTm n}

def densityArgs (p m x : PTm n) := pairT (pairT p m) x

def unitDensity (D : PTm 2) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let m := sndT (fstT (var 1))
  divide (inst2 D (tupleWord p m (var 0)) (sndT (var 1))) (natCode (Tuple.total p m one))

ipra_subst densityArgs

theorem unitDensity_at (D : PTm 2) (p m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (unitDensity D) i (densityArgs p m x) ≐
      divide (inst2 D (tupleWord p m i) x) (natCode (Tuple.total p m one)) := by
  ipra_eval! [unitDensity,densityArgs,subst_divide,subst_inst2,subst_tupleWord,subst_natCode,Tuple.subst_total]

theorem unitDensity_swap (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] centralUnits D p m x)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] inst2 (unitDensity D) (tupleMul p m i j) (densityArgs p m x) ≐
      inst2 (unitDensity D) (tupleMul p m j i) (densityArgs p m x) := by
  refine (unitDensity_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (unitDensity_at _ _ _ _ _).eqSymm)
  refine divide_rationalEq_congr (nat_nonzero _ (Tuple.total_pos m one hp)) ?_ (rationalEq_refl _)
  ipra_rw [tupleWord_mul_modular hp hm hi hj,tupleWord_mul_modular hp hm hj hi]
    using [subst_rationalEq,subst_inst2]
  exact centralUnits_at h (tupleWord_lt_modular hp hm i) (tupleWord_frame_modular hp hm hi)
    (tupleWord_lt_modular hp hm j) (tupleWord_frame_modular hp hm hj)

theorem unitDensity_central (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] centralUnits D p m x) :
    Γ ⊢[PRAAx] central (unitDensity D) (Tuple.total p m one) (Tuple.args p m one) (densityArgs p m x) := by
  unfold central centralRow
  ipra_enter [hi,hj] with [hp,hm,h] using [subst_centralUnits,subst_densityArgs,Tuple.subst_total,
    Tuple.subst_args,subst_rationalEq,subst_inst2,subst_pairT]
  exact rationalEq_of_eq (unitDensity_swap hp hm h hi hj)

#print axioms unitDensity_at
#print axioms unitDensity_swap
#print axioms unitDensity_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
