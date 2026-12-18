import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedEnergy
import IPRADerivations.Combinatorics.WeightedTests.MatrixCodePaths

/-! # Row and column coordinates of modular matrix keys

Packed matrix keys use the same radix order as the finite general
linear group. Identify the entries and the identity in the two codes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot hiding digit subst_digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_block)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalIntegerNormalization (normalize_integer)
open RationalMatrixAlgebra (identityMat subst_identityMat identityMat_diag identityMat_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d i j : PTm n}

theorem natural_pair (x : PTm n) :
    Γ ⊢[PRAAx] natCode x ≐ pairT (pairT x zero) zero := by
  refine (normalize_integer (ZT.ofNat x) (ZT.ofNat x) one (le_refl _) (by ipra_lc)).eqTrans ?_
  exact Common.congrPairT (Common.congrPairT (monus_zero x) (zero_monus x)) (.eqRefl _)

theorem digit_natural (p x : PTm n) :
    Γ ⊢[PRAAx] digit p (natCode x) ≐ rem x p := by
  ipra_rw [natural_pair] using [subst_digit]
  unfold digit RationalPrimeDivisibility.pairRepresentative
  ipra_rw* [fst_pair,snd_pair,mul_zero,add_zero]

theorem readDigit_entry (A i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] readDigit p d A i j ≐ Coded.matrixEntry p d A i j :=
  digit_block A i hp hj

theorem rectKey_matrixEntry (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] Coded.matrixEntry p d (rectKey A d d p) i j ≐ digit p (cell A i j) :=
  (readDigit_entry _ _ hp hj).eqSymm.eqTrans (readDigit_key _ hp hi hj)

theorem identity_digit (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (cell (identityMat d) i j) ≐ eqb i j := by
  have e : Γ ⊢[PRAAx] cell (identityMat d) i j ≐ natCode (eqb i j) := by
    ipra_cases eq_or_ne i j as [e,ne] with [hi,hj]
    · ipra_rw [eqb_of_eq e] using [subst_natCode]
      exact identityMat_diag _ _ _ hi hj e
    ipra_rw [eqb_of_ne ne] using [subst_natCode]
    exact identityMat_off _ _ _ hi hj ne
  ipra_rw [e,digit_natural] using [subst_digit]
  exact (Division.div_mod_of_lt (Common.pos_of_two_le hp)
    (lt_of_le_of_lt (Common.eqb_le_one _ _) hp)).andE₂

theorem rectKey_identity (d : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rectKey (identityMat d) d d p ≐ Coded.identity p d := by
  have pos := le_trans Common.one_le_two hp
  apply eq_of_readDigit pos (rectKey_lt _ _ _ pos) (Coded.identity_lt d hp)
  unfold sameDigits
  ipra_enter [hi,hj] with [hp,pos] using [subst_readDigit,subst_rectKey,subst_identityMat,Coded.subst_identity]
  exact (readDigit_key _ pos hi hj).eqTrans ((identity_digit hp hi hj).eqTrans
    ((readDigit_entry _ _ pos hj).eqTrans (Coded.entry_identity hp hi hj)).eqSymm)

#print axioms rectKey_identity

end LeanProofs.IPRA.Analysis.RationalLatticeBox
