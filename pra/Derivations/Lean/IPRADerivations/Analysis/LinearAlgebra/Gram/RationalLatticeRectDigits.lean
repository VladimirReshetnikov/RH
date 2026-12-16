import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectKey

/-! # Recover every entry residue from a packed rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixAlgebra (matEq matEq_at subst_matEq)
open RationalMatrixTraceAndProjectors (matSub matSub_at subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z M q t i j : PTm n}


private theorem entry_bound (X i t : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      lt (inst2 entryDigit (var 0) (Syn.shift (pairT M (pairT X i)))) (Syn.shift M)) := by
  ipra_enter [_hi] with [hm] using [subst_pairT]
  exact lt_congr (entryDigit_at _ _ _ _).eqSymm (.eqRefl _) (digit_lt _ hm)

private theorem row_bound (X q t : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      lt (inst2 packedRow (var 0) (Syn.shift (pairT M (pairT t X)))) (Syn.shift (pw M t))) := by
  ipra_enter [_hi] with [hm] using [subst_pairT]
  exact lt_congr (packedRow_at _ _ _ _).eqSymm (.eqRefl _)
    (packed_lt _ _ _ _ (entry_bound _ _ _ hm))

theorem rectKey_lt (X q t : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] lt (rectKey X q t M) (pw (pw M t) q) :=
  packed_lt _ _ _ _ (row_bound X q t hm)

theorem rectKey_row (X t : PTm n) (hm : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] rem (quo (rectKey X q t M) (pw (pw M t) i)) (pw M t) ≐ rowKey X M i t :=
  (packed_digit _ _ _ _ _ (row_bound X q t hm) hi).eqTrans (packedRow_at _ _ _ _)

theorem rowKey_entry (X i : PTm n) (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] rem (quo (rowKey X M i t) (pw M j)) M ≐ digit M (cell X i j) :=
  (packed_digit _ _ _ _ _ (entry_bound X i t hm) hj).eqTrans (entryDigit_at _ _ _ _)

theorem rectKey_entry (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M)
    (hi : Γ ⊢[PRAAx] lt i q) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] digit M (cell X i j) ≐ digit M (cell Y i j) := by
  have row := (rectKey_row X t hm hi).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)).eqTrans (rectKey_row Y t hm hi))
  exact (rowKey_entry X i hm hj).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF row (.eqRefl _)) (.eqRefl _)).eqTrans (rowKey_entry Y i hm hj))

#print axioms rectKey_lt
#print axioms rectKey_entry

end LeanProofs.IPRA.Analysis.RationalLatticeBox
