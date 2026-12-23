import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Invert a square matrix by testing a single column

Triviality of the right kernel on columns implies triviality on
rectangles. Transpose to use the left-kernel frame test and then
transpose back. The argument does not require a prime modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open GRH (coef_congr coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t r A X : PTm n}

def trivialColumns (p m t A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (size p t one)) ⟶
    mul (Syn.shift p) (Syn.shift m) (Syn.shift t) one (Syn.shift A) (var 0) ≐ zero ⟶
    var 0 ≐ zero)

ipra_subst trivialColumns [subst_size,subst_mul,Syn.shift,Syn.subst_subst]

theorem column_vanishes (h : Γ ⊢[PRAAx] trivialColumns p m t A)
    (hx : Γ ⊢[PRAAx] lt X (size p t one)) (kill : Γ ⊢[PRAAx] mul p m t one A X ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  ipra_elim h at X with [hx,kill] using [trivialColumns,subst_size,subst_mul]

theorem rectangle_vanishes (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] trivialColumns p m t A)
    (hx : Γ ⊢[PRAAx] lt X (size p t r)) (kill : Γ ⊢[PRAAx] mul p m t r A X ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  refine ext hp hx (zero_lt _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h,kill] using [subst_trivialColumns,subst_mul,subst_entry]
  have col := column_vanishes h (column_size _ _ _ hp) (kernel_column hp kill hj)
  exact (column_at _ _ hp hi).eqSymm.eqTrans
    ((coef_congr (.eqRefl _) col (.eqRefl _)).eqTrans
      ((coef_zero_word hp _).eqTrans (coef_zero_word hp _).eqSymm))

theorem transposed_kernel (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p m t))
    (h : Γ ⊢[PRAAx] trivialColumns p m t A) (hx : Γ ⊢[PRAAx] lt X (size p r t))
    (kill : Γ ⊢[PRAAx] mul p r t m X (transpose p m t A) ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  have vanish := (transpose_mul _ _ _ _ _ hp).eqSymm.eqTrans
    ((transpose_eq _ _ _ kill).eqTrans (transpose_zero _ _ hp))
  ipra_rw [transpose_transpose hp ha] at vanish using [subst_mul]
  have van := rectangle_vanishes hp h (transpose_lt _ _ _ hp) vanish
  exact (transpose_transpose hp hx).eqSymm.eqTrans
    ((transpose_eq _ _ _ van).eqTrans (transpose_zero _ _ hp))

theorem frame_of_columns (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p t t))
    (h : Γ ⊢[PRAAx] trivialColumns p t t A) : Γ ⊢[PRAAx] frameTest p t t A ≐ one := by
  have pos := le_trans Common.one_le_two hp
  have trans : Γ ⊢[PRAAx] frameTest p t t (transpose p t t A) ≐ one := by
    refine frame_of_trivial_target pos (trivial_of_zero pos ?_)
    ipra_enter [hx,e] with [pos,ha,h] using
      [subst_trivialColumns,subst_size,subst_mul,subst_transpose]
    exact transposed_kernel pos ha h hx (e.eqSymm.eqTrans (zero_mul_matrix _ _ _ _ pos))
  have b := frameTest_transpose hp (transpose_lt _ _ _ pos) trans
  ipra_rw [transpose_transpose pos ha] at b using [subst_frameTest]
  exact b

theorem basisChange_of_columns (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p t t))
    (h : Γ ⊢[PRAAx] trivialColumns p t t A) :
    Γ ⊢[PRAAx] basisChange p t A (frameInverse p t t A) :=
  .andI ha (frameInverse_spec (frame_of_columns hp ha h))

#print axioms column_vanishes
#print axioms rectangle_vanishes
#print axioms transposed_kernel
#print axioms frame_of_columns
#print axioms basisChange_of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
