import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeCodeRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeWord
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox

/-! # Packing the least nonnegative residues of an integral column

The modulus d may vary while the storage radix B stays fixed. Each
entry decodes to a natural below d, and one integral correction column
certifies the congruence even for negative input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalResidueColumn

open_ipra
open LeanProofs.IPRA.Foundations.FiniteSetExponential (ev_curry_of_lt rem_of_lt)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalDigitColumns (column subst_column cell_read)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (digits digits_at digit digit_lt subst_digit digit_natural
  quotient subst_quotient quotient_spec)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm matEq_refl)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X m d B i : PTm n}

def code (X m d B : PTm n) :=
  Foundations.FiniteSetExponential.code digits m B (pairT d X)

def correction (X m d B : PTm n) := quotient d (column m B (code X m d B)) X m

ipra_subst code [Foundations.FiniteSetExponential.code,subst_ap2,subst_pairT]
ipra_subst correction [subst_quotient,subst_column,subst_code]

theorem code_lt (X m d : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lt (code X m d B) (pw B m) :=
  Foundations.FiniteSetExponential.code_lt digits (Common.pos_of_one_le hB) m (pairT d X)

theorem read (X : PTm n) (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] dg B i (code X m d B) ≐ digit d (cell X i zero) := by
  have e := digits_at (Γ := Γ) i X d
  have small := lt_congr e.eqSymm (.eqRefl B) (lt_of_lt_of_le (digit_lt _ hd) fit)
  exact (ev_curry_of_lt digits (Common.pos_of_one_le (le_trans hd fit)) hi small).eqTrans e

theorem entry (X : PTm n) (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (column m B (code X m d B)) i zero ≐ natCode (digit d (cell X i zero)) :=
  (cell_read B (code X m d B) hi (le_refl one)).eqTrans (natCode_congr (read X hd fit hi))

theorem residue (X : PTm n) (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] digit d (cell (column m B (code X m d B)) i zero) ≐ digit d (cell X i zero) := by
  ipra_rw [entry X hd fit hi,digit_natural] using [subst_digit]
  exact rem_of_lt (Common.pos_of_one_le hd) (digit_lt _ hd)

theorem round (ix : Γ ⊢[PRAAx] integerRect X m one)
    (hd : Γ ⊢[PRAAx] le one d) (fit : Γ ⊢[PRAAx] le d B) :
    let c := code X m d B
    let Z := correction X m d B
    Γ ⊢[PRAAx] lt c (pw B m) ⋏ integerRect Z m one ⋏
      matEq (column m B c) (matAdd X (scaleMat (natCode d) Z m one) m one) m one := by
  intro c Z
  have q := quotient_spec hd (RationalDigitColumns.integer m B (code X m d B)) ix (by
    ipra_enter [hi] with [hd,fit] using [subst_digit,subst_cell,subst_column,subst_code]
    exact residue _ hd fit hi)
  refine .andI (code_lt X m d (le_trans hd fit)) (.andI q.andE₁ ?_)
  exact matEq_trans (matEq_symm (matAdd_sub_cancel (column m B c) X m one))
    (matEq_trans (matAdd_congr_matEq q.andE₂ (matEq_refl X m one)) (matAdd_comm _ _ m one))

#print axioms code_lt
#print axioms read
#print axioms entry
#print axioms residue
#print axioms round

end LeanProofs.IPRA.Analysis.RationalResidueColumn
