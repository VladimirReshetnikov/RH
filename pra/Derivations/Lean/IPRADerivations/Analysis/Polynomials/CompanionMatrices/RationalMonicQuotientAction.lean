import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCancellation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarAction
import IPRADerivations.Foundations.SequenceEntries

/-! # Compute flat coefficients for products and quotients

The output is a list of rational numbers in the power basis. Reading
it back restores the exact multiplication action, so the quotient
identity can be checked without any extra polynomial witness. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMonicAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length sequence_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (embed_congr)
open RationalMonicCancellation (undo_action)
open RationalMonicCommutation (commute)
open RationalMonicInverseCheck (witness)
open RationalMonicRepresentation (regular)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (subst_scalarRows)
open RationalMonicSplitProduct (productRemainder)
open RationalScalarRows (rows read read_cell subst_rows)
open RationalSquareComposition (mul same compose refl assoc)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatBody : PTm 2 := cell (var 1) (var 0) zero
def flat (X m : PTm n) := sequence flatBody m X

ipra_subst flat [subst_sequence]

theorem flat_at (X m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (flat X m) i ≐ cell X i zero := by
  simpa only [flat,flatBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,PTm.subst_zero] using sequence_decode flatBody (x := X) hi

theorem flat_action (F X m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action F (rows (flat X m) m) m) (action F X m) m := by
  apply actions _ _ _ _ hm
  apply sequence_eq_of_entries
  ipra_enter [hi] using [subst_scalarRows,subst_rows,subst_flat]
  exact (read _ _ _ hi).eqTrans
    ((embed_congr (flat_at _ _ _ hi)).eqTrans (read_cell _ _ _ hi).eqSymm)

def productList (F X Y m : PTm n) := flat (productRemainder F X Y m) m
def quotientList (F X D m : PTm n) := productList F (witness F D m) X m

ipra_subst productList [subst_flat,RationalMonicSplitProduct.subst_productRemainder]
ipra_subst quotientList [subst_productList,witness,subst_rows,
  RationalMonicRepresentation.subst_inverse,RationalMonicScalarNorm.subst_multiplicationMatrix]

theorem product_list (F X Y m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (action F (rows (productList F X Y m) m) m)
      (mul (action F X m) (action F Y m) m) m :=
  RationalSquareComposition.trans (flat_action F _ m hm) (product F X Y m hm len hf)

theorem quotient_list (F X D m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m) :
    Γ ⊢[PRAAx] same (action F X m)
      (mul (action F D m) (action F (rows (quotientList F X D m) m) m) m) m := by
  let W := witness F D m
  have u := undo_action F D X m hm len hf hd hx reg
  have e := RationalSquareComposition.trans (RationalSquareComposition.symm u)
    (product F W (productRemainder F D X m) m hm len hf)
  have a := compose (refl (action F W m) m) (product F D X m hm len hf)
  have b := RationalSquareComposition.symm (assoc (Γ := Γ) (action F W m) (action F D m) (action F X m) m)
  have c := compose (commute (Γ := Γ) F W D m) (refl (action F X m) m)
  have d := assoc (Γ := Γ) (action F D m) (action F W m) (action F X m) m
  have f := compose (refl (action F D m) m) (RationalSquareComposition.symm (product_list F W X m hm len hf))
  exact RationalSquareComposition.trans e (RationalSquareComposition.trans a
    (RationalSquareComposition.trans b (RationalSquareComposition.trans c
      (RationalSquareComposition.trans d f))))

#print axioms flat_action
#print axioms product_list
#print axioms quotient_list

end LeanProofs.IPRA.Analysis.RationalMonicAction
