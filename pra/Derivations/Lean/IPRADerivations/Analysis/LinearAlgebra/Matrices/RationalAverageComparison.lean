import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

/-! # Comparing two matrix averages by testing each summand

The test matrices can differ on the two sides. This allows a second
application with the roles of the averaging indices exchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open GaussianRationalSyntheticBounds (natCode add_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalDivision (reciprocal)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_add
  matTrace_scale matTrace_mul_cyclic)
open RationalGreedySubspaceSelection (matAvg matSum matSum_zero matSum_succ subst_matSum subst_matAvg)
open RationalBlockTriangular (matMul_zero_right)
open RationalLocalExceptional (matMul_add_right)
open RationalLocalInversion (scaleMat_mul_left)
open private natCode_reciprocal_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

def test (D A m : PTm n) := matTrace (matMul D A m m m) m

ipra_subst test [subst_matTrace,subst_matMul]

def testLe (F B : PTm 2) (D E N x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (test (Syn.shift D) (inst2 F (var 0) (Syn.shift x)) (Syn.shift m))
      (test (Syn.shift E) (inst2 B (var 0) (Syn.shift y)) (Syn.shift m)))

ipra_subst testLe [Syn.shift_subst,Syn.subst_shift]

theorem test_at {F B : PTm 2} {D E N x y m j : PTm n} (h : Γ ⊢[PRAAx] testLe F B D E N x y m)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalLE (test D (inst2 F j x) m) (test E (inst2 B j y) m) := by
  ipra_elim h at j with [hj] using [testLe,subst_test,subst_inst2]

theorem test_succ (F : PTm 2) (D j x m : PTm n) :
    Γ ⊢[PRAAx] test D (matSum F (succ j) x m) m ≐
      add (test D (matSum F j x m) m) (test D (inst2 F j x) m) :=
  (matTrace_congr_matEq (matEq_trans (matMul_congr_right D m m m (matSum_succ F j x m))
    (matMul_add_right D _ _ m m m))).eqTrans (matTrace_add _ _ m)

theorem test_sum {F B : PTm 2} {D E N x y m : PTm n} (h : Γ ⊢[PRAAx] testLe F B D E N x y m)
    (j : PTm n) :
    Γ ⊢[PRAAx] le j N ⟶ rationalLE (test D (matSum F j x m) m) (test E (matSum B j y m) m) := by
  ipra_binduct j using [subst_rationalLE,subst_test,subst_matSum]
  · refine .impI ?_
    have z (A : PTm 2) (T u : PTm n) := matTrace_congr_matEq
      (matEq_trans (matMul_congr_right (Γ := Γ) T m m m (matSum_zero A u m)) (matMul_zero_right _ _ _ _))
    exact (rationalLE_congr (z F D x).eqSymm (z B E y).eqSymm (reflexive _)).wk
  · ipra_step [ih] with [h] using [subst_testLe,subst_rationalLE,subst_test,subst_matSum]
    refine .impI ?_
    exact rationalLE_congr (test_succ F _ _ _ _).eqSymm (test_succ B _ _ _ _).eqSymm
      (add_monotone _ _ _ _ (ih.wk.impE (le_of_lt Prf.hyp0)) (test_at h.wk Prf.hyp0))

theorem test_avg (F : PTm 2) (D N x m : PTm n) :
    Γ ⊢[PRAAx] test D (matAvg F N x m) m ≐
      multiply (reciprocal (natCode N)) (test D (matSum F N x m) m) :=
  (matTrace_congr_matEq (scaleMat_mul_left _ D _ m m m)).eqTrans (matTrace_scale _ _ m)

theorem average_le {F B : PTm 2} {D E N x y m : PTm n}
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] testLe F B D E N x y m) :
    Γ ⊢[PRAAx] rationalLE (test D (matAvg F N x m) m) (test E (matAvg B N y m) m) :=
  rationalLE_congr (test_avg F D N x m).eqSymm (test_avg B E N y m).eqSymm
    (multiply_monotone _ _ _ (le_of_lt (natCode_reciprocal_pos hN))
      ((test_sum h N).impE (le_refl _)))

#print axioms average_le

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
