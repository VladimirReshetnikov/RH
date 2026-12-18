import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMaskCount
import IPRADerivations.Combinatorics.FiniteRetraction

/-! # Two directions of coverage for a coordinate mask

A numerical test selects the nonzero entries. Coverage requires the
decoder to return each selected index to the list. Inclusion requires
all list entries to pass the test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalGramDiagonal (weight_read)
open RationalMatrixAlgebra (diagMat_diag)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J N t z i : PTm n} {w p q : PTm 2}

def covered (w p q : PTm 2) (J N t z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 w (var 0) (Syn.shift t) ≐ zero) ⟶
    let j := inst2 q (var 0) (Syn.shift z)
    lt j (Syn.shift J) ⋏ inst2 p j (Syn.shift z) ≐ var 0)

def included (w p : PTm 2) (J t z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    neg (inst2 w (inst2 p (var 0) (Syn.shift z)) (Syn.shift t) ≐ zero))

ipra_subst covered [neg,Syn.subst_shift,Syn.shift_subst]
ipra_subst included [neg,Syn.subst_shift,Syn.shift_subst]

theorem covered_at (h : Γ ⊢[PRAAx] covered w p q J N t z) (hi : Γ ⊢[PRAAx] lt i N)
    (a : Γ ⊢[PRAAx] neg (inst2 w i t ≐ zero)) :
    Γ ⊢[PRAAx] lt (inst2 q i z) J ⋏ inst2 p (inst2 q i z) z ≐ i := by
  ipra_elim h at i with [hi,a] using [covered,neg]

theorem included_at (h : Γ ⊢[PRAAx] included w p J t z) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] neg (inst2 w (inst2 p i z) t ≐ zero) := by
  ipra_elim h at i with [hi] using [included,neg]

theorem mask_selected (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] neg (inst2 w i t ≐ zero)) :
    Γ ⊢[PRAAx] cell (mask (sgB w) N t) i i ≐ natCode one := by
  refine (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans
    ((weight_read _ _ _ _ hi).eqTrans (natCode_congr ?_))
  rw [inst2_sgB]
  exact Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero a)

theorem mask_omitted (hi : Γ ⊢[PRAAx] lt i N) (a : Γ ⊢[PRAAx] inst2 w i t ≐ zero) :
    Γ ⊢[PRAAx] cell (mask (sgB w) N t) i i ≐ natCode zero := by
  refine (diagMat_diag _ _ _ _ hi hi (.eqRefl _)).eqTrans
    ((weight_read _ _ _ _ hi).eqTrans (natCode_congr ?_))
  rw [inst2_sgB]
  exact (Common.congrSg a).eqTrans Signum.sg_zero

#print axioms covered_at
#print axioms included_at
#print axioms mask_selected
#print axioms mask_omitted

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
