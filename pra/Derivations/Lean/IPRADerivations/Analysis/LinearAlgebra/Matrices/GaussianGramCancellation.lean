import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityAverage

/-! # The Gram residual on a retained row

A row of the identity kernel reads a single unaveraged error.
The model term then cancels between the two errors, leaving
V(C − I) − (U − V) = VC − U. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply recode)
open RationalDivision (reciprocal multiply_reciprocal_left multiply_one_left rationalEq_of_eq
  rationalEq_symm rationalEq_trans rationalEq_recode)
open RationalMatrixAlgebra
open RationalMatrixFamilies (rowBody mix_identity)
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matSub_congr_matEq matSub_common_right)
open RationalNaturalScaling (nat_nonzero)
open RationalRealification (realify_id realify_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y s i N : PTm n}

theorem total_of_realified
    (e : Γ ⊢[PRAAx] matEq (realified A s s) (realified B s s) (s*two) (s*two)) :
    Γ ⊢[PRAAx] rationalEq (total A s s) (total B s s) := by
  have h := matEq_refl (Γ := Γ) (identityMat (s*two)) (s*two) (s*two)
  have a := norm_eq_total h (matEq_refl _ _ _) (coordinates A s s)
  have b := norm_eq_total h e (coordinates B s s)
  let c := natCode (two : PTm n)
  have cancel (x : PTm n) : Γ ⊢[PRAAx] multiply (reciprocal c) (multiply c x) ≐ recode x :=
    (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_reciprocal_left c (nat_nonzero two Common.one_le_two)) (.eqRefl _)).eqTrans
        (multiply_one_left _))
  have eq := multiply_congr (.eqRefl (reciprocal c)) (a.eqSymm.eqTrans b)
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode _))
    (rationalEq_trans (rationalEq_of_eq ((cancel _).eqSymm.eqTrans (eq.eqTrans (cancel _))))
      (rationalEq_recode _))

theorem identity_average (E : PTm 2) (s t : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (realified (average rowBody E N (pairT (identityMat N) i) t s) s s)
      (realified (inst2 E i t) s s) (s*two) (s*two) :=
  matEq_trans (matEq_symm (weighted_of_realizes _ _ (realizes_realifiedRows E s N t)))
    (matEq_trans (mix_identity _ _ _ hi) (matEq_of_eq (realifiedRows_at E s t i)))

theorem realified_residual (V W U s : PTm n) :
    let k := s*two
    Γ ⊢[PRAAx] matEq (realified (residual V W U s) s s)
      (matSub (matMul (realified V s s) (realified W s s) k k k) (realified U s s) k k) k k := by
  refine matEq_symm (realizes_sub ?_ (matEq_refl _ _ _))
  exact matEq_trans (realify_mul _ _ _ _ _ _ _)
    (matEq_symm (realified_of_parts (parts_product (coordinates _ _ _) (coordinates _ _ _))))

private theorem cancel (V W U s : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matSub (matMul V (matSub W (identityMat s) s s) s s s) (matSub U V s s) s s)
      (matSub (matMul V W s s s) U s s) s s := by
  refine matEq_trans (matSub_congr_matEq (matMul_sub_right _ _ _ _ _ _) (matEq_refl _ _ _)) ?_
  exact matEq_trans (matSub_congr_matEq
    (matSub_congr_matEq (matEq_refl _ _ _) (matMul_id_right _ _ _)) (matEq_refl _ _ _))
    (matSub_common_right _ _ _ _ _)

theorem gram_cancellation (V W U : PTm n)
    (e : Γ ⊢[PRAAx] matEq (realified X s s)
      (realified (SpreadCodedMatrixAlgebra.matSub U V s s) s s) (s*two) (s*two)) :
    let D := SpreadCodedMatrixAlgebra.matSub W (SpreadCodedMatrixAlgebra.matId s) s s
    Γ ⊢[PRAAx] rationalEq (total (residual V D X s) s s) (total (residual V W U s) s s) := by
  intro D
  refine total_of_realified (matEq_trans (realified_residual V D X s) ?_)
  refine matEq_trans ?_ (matEq_symm (realified_residual V W U s))
  refine matEq_trans (matSub_congr_matEq ?_ ?_) (cancel _ _ _ _)
  · refine matMul_congr_right _ _ _ _ (matEq_symm (realizes_sub (matEq_refl _ _ _) ?_))
    exact matEq_symm (matEq_trans (realified_of_parts (parts_id s)) (realify_id s))
  exact matEq_trans e (matEq_symm (realizes_sub (matEq_refl _ _ _) (matEq_refl _ _ _)))

#print axioms total_of_realified
#print axioms identity_average
#print axioms realified_residual
#print axioms gram_cancellation

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
