import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix

/-! # A diagonal weight invariant under a permutation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (commutes)
open RationalDivision (rationalEq_of_eq)
open RationalFiberProjector (fibers rowSupport intertwines)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra (identityMat_off)
open RationalPermutationMatrix (matrix subst_matrix matrix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t z i j : PTm n} {w p : PTm 2}

def fixed (w p : PTm 2) (N t z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 w (inst2 p (var 0) (Syn.shift z)) (Syn.shift t) ≐ inst2 w (var 0) (Syn.shift t))

ipra_subst fixed [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem fixed_at (h : Γ ⊢[PRAAx] fixed w p N t z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 w (inst2 p i z) t ≐ inst2 w i t := by
  ipra_elim h at i with [hi] using [fixed,subst_inst2]

theorem fixed_miss (h : Γ ⊢[PRAAx] fixed w p N t z) (hi : Γ ⊢[PRAAx] lt i N)
    (miss : Γ ⊢[PRAAx] neg (inst2 w i t ≐ inst2 w j t)) :
    Γ ⊢[PRAAx] neg (inst2 p i z ≐ j) :=
  .impI (miss.wk.impE ((fixed_at h hi).eqSymm.wk.eqTrans (congrInst2 w Prf.hyp0 (.eqRefl _))))

theorem fixed_commutes (r : Γ ⊢[PRAAx] boundedRange p N z)
    (h : Γ ⊢[PRAAx] fixed w p N t z) :
    Γ ⊢[PRAAx] commutes (mask w N t) (matrix p N z) N := by
  apply intertwines
  unfold fibers rowSupport
  ipra_enter [hi,hj,miss] with [h,r] using [subst_inst2,subst_fixed,subst_boundedRange,
    subst_rationalEq,subst_cell,subst_matrix,subst_scalarZero]
  exact rationalEq_of_eq ((matrix_at _ _ hi hj).eqTrans
    (identityMat_off _ _ _ (range_at _ _ _ _ r hi) hj (fixed_miss h hi miss)))

#print axioms fixed_at
#print axioms fixed_commutes

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
