import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantFamily
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicTables
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDigitGap

/-! # Unit entry bound for the cyclotomic multiplication tables

Each row in the quotient is a difference of two rows picked from a
zero-padded identity. Both entries are bits, so their difference has
magnitude at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMetric (subst_bounded)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (vcatMat_top vcatMat_bot)
open RationalBlockTriangular (zeroMat_at)
open RationalDeterminantFamily (boundedEntries)
open RationalDivision (rationalEq_of_eq)
open RationalEmbeddedLength (entries column subst_entries)
open RationalGaussianEmbedding (subst_embed)
open RationalMatrixAlgebra (identityMat identityMat_diag identityMat_off)
open RationalSignedInteger (natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R r h s m i j : PTm n}

namespace RationalRowLookup

theorem padded_identity (hi : Γ ⊢[PRAAx] lt i (h+s)) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (pad (identityMat h) h s h) i j ≐ natCode (eqb i j) := by
  ipra_rcases lt_or_le i h as low | high with [hi,hj]
  · refine (vcatMat_top _ _ _ _ _ _ _ low hj).eqTrans ?_
    ipra_rcases eq_or_ne i j as e | ne with [low,hj]
    · exact (identityMat_diag _ _ _ low hj e).eqTrans (natCode_congr (eqb_of_eq e)).eqSymm
    exact (identityMat_off _ _ _ low hj ne).eqTrans (natCode_congr (eqb_of_ne ne)).eqSymm
  have ne := Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le hj high))
  exact (vcatMat_bot _ _ _ _ _ _ _ high hi hj).eqTrans
    ((zeroMat_at _ _ _ _ (Order.monus_lt_of_le_of_lt_add high hi) hj).eqTrans
      (natCode_congr (eqb_of_ne ne)).eqSymm)

theorem pick_digit (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j h)
    (ok : Γ ⊢[PRAAx] lt (entry F i) (h+s)) :
    Γ ⊢[PRAAx] rationalEq (cell (pick F h s r) i j) (natCode (eqb (entry F i) j)) :=
  rationalEq_of_eq ((rows_at F _ hi hj).eqTrans (padded_identity ok hj))

theorem induced_entries (rep : Γ ⊢[PRAAx] representatives R h s)
    (ok : Γ ⊢[PRAAx] compatible F R h s) :
    Γ ⊢[PRAAx] entries (induced F R h s) h h one := by
  unfold entries column
  ipra_enter [hj,hi] with [rep,ok] using
    [subst_cell,subst_embed,subst_bounded,subst_induced,subst_representatives,subst_compatible]
  ipra_scope [_,_] sh _
  have ext := lt_of_lt_of_le hi (le_add_right _ (sh s))
  have left := valid_at ok.andE₁ ext
  have right := valid_at ok.andE₁ (representative rep ext).andE₂.andE₁
  have throughBound := lt_congr (through_at (sh F) (sh R) hi).eqSymm (.eqRefl _) right
  exact RationalDigitGap.cell_bound hi hj (pick_digit hi hj left) (pick_digit hi hj throughBound)
    (Common.eqb_le_one _ _) (Common.eqb_le_one _ _)

#print axioms induced_entries

end RationalRowLookup

namespace RationalCyclotomic

theorem shift_entries (t : PTm n) (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] entries (shiftMatrix h s t) h h one :=
  RationalRowLookup.induced_entries (ref_valid hs hm) (rotate_ok _ hs hm)

theorem basis_entries (m : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] boundedEntries (basis (m*s) s) (m*s) (m*s) one := by
  unfold boundedEntries
  ipra_enter [hi] with [hs] using [subst_entries,subst_entry,subst_basis]
  ipra_scope i sh _
  ipra_rw [basis_at (sh s) hi] using [subst_entries]
  exact shift_entries i hs (mul_comm (sh m) (sh s))

#print axioms basis_entries

end RationalCyclotomic

end LeanProofs.IPRA.Analysis
