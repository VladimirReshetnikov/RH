import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenSign

/-! # Read a supporting motion from a discarded term

An adapted sum can use an index from the original list to specify
its flag geometry. The original term need not vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalMatrixFamilies
open RationalBlockTriangular
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R : PTm 2} {M B m g t f y L N E a C i j : PTm n}

theorem discarded_value {b : PTm n}
    (nz : Γ ⊢[PRAAx] neg (matEq (inst2 (discarded X F) j
      (pairT i (input b m g t f y))) (zeroMat m m) m m)) :
    let w := pairT i (input b m g t f y)
    Γ ⊢[PRAAx] neg (position (inst2 X j w) g t f ≐ t) ⋏
      neg (matEq (inst2 F j w) (zeroMat m m) m m) := by
  intro w
  have miss : Γ ⊢[PRAAx] neg (inst2 (check X) j w ≐ inst2 blocks j w) := by
    apply Prf.impI
    apply nz.wk.impE
    apply matEq_of_eq
    have e : (inst2 (check X) j w ≐ inst2 blocks j w) :: Γ ⊢[PRAAx]
        inst2 (discarded X F) j w ≐ zeroMat (inst2 width j w) (inst2 width j w) := by
      simp only [discarded,inst2,subst_omitAt]
      exact condVal_one (eqb_of_eq Prf.hyp0)
    exact e.eqTrans (by unfold w; ipra_rw [width_at] using [subst_zeroMat])
  have e : Γ ⊢[PRAAx] inst2 (discarded X F) j w ≐ inst2 F j w := by
    simp only [discarded,inst2,subst_omitAt]
    exact condVal_zero (eqb_of_ne miss)
  have eq := check_at (Γ := Γ) X i j b m g t f y
  have ht := blocks_at (Γ := Γ) i j b m g t f y
  exact .andI (.impI (miss.wk.impE (eq.wk.eqTrans (Prf.hyp0.eqTrans ht.wk.eqSymm))))
    (.impI (nz.wk.impE (matEq_trans (matEq_of_eq e.wk) Prf.hyp0)))

theorem discarded_item (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j B) :
    let u := source N m g t f E C y
    let w := pairT i u
    (Γ ⊢[PRAAx] neg (matEq (inst2 (discarded X F) j w) (zeroMat m m) m m)) →
    (Γ ⊢[PRAAx] neg (position (inst2 X j w) g t f ≐ t) ⋏
      single (inst2 X j w) (inst2 A i u) (inst2 R i u) g t f N E a C L) := by
  intro u w nz
  have orig := discarded_value nz
  exact .andI orig.andE₁ ((item_at data hi hj).impE orig.andE₂)

#print axioms discarded_value
#print axioms discarded_item

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
