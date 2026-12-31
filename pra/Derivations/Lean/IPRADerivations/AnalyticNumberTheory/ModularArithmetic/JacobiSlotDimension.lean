import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormRead

/-! # Reading the norm selectors at an equal dimension

An order can store its dimension in a different product order from
the cyclic row generator. Only the shape parameters change here.
The two matrices and their index programs remain unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (inverse)
open ColumnFrames (projectors subst_projectors)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDoubleCoset (slotReads subst_slotReads)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNormRows (conjugatePair subst_conjugatePair subst_pair)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p h M T m r H X E a C P Q k N : PTm n} {v u err : ZT n}
  (e : Γ ⊢[PRAAx] m*r ≐ N) (d : Γ ⊢[PRAAx] selectionData p h M T m H X E a C r)
  (div : Γ ⊢[PRAAx] dvd p k)
  (pair : Γ ⊢[PRAAx] RationalNormRows.pair P Q N k ⋏ conjugatePair E a C N P Q)
  (tr : Γ ⊢[PRAAx] matEq (matAdd P Q N N)
    (scaleMat (normalize v one) (identityMat N) N N) N N)
  (inv : Γ ⊢[PRAAx] inverse v k u err)

include e d div pair tr inv

theorem projectors_at :
    Γ ⊢[PRAAx] projectors normSlots p E a C N m (normSlotArgs p h M T m r Q (normalize u one)) := by
  ipra_rw [← e] at pair using [subst_pair,subst_conjugatePair]
  ipra_rw [← e] at tr using [subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat]
  ipra_rw [← e] using [subst_projectors]
  exact norm_projectors d div pair.andE₁ pair.andE₂ tr inv

theorem slot_reads_at {K j : PTm n}
    (ik : Γ ⊢[PRAAx] integralRect p K one r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] slotReads normSlots p E C N m (normSlotArgs p h M T m r Q (normalize u one))
      (normSlotRow M H m K r Q j) j := by
  ipra_rw [← e] at pair using [subst_pair,subst_conjugatePair]
  ipra_rw [← e] at tr using [subst_matEq,subst_matAdd,subst_scaleMat,subst_identityMat]
  ipra_rw [← e] using [subst_slotReads]
  exact norm_slot_reads d div pair.andE₁ pair.andE₂ tr inv ik hj

#print axioms projectors_at
#print axioms slot_reads_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
