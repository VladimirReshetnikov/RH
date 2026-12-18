import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConstantWeight

/-! # Exact coefficients of the monic quotient by one

The action of the unit on the first column gives every coefficient
of the solver's answer. Consequently, division by one preserves
values at arbitrary arguments, including approximate roots. -/

set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalMonicQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMonicRemainderSpecialization (sequences_equal_of_entries)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (constant_evaluation evaluate_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDiagonalDeterminant (diagonal subst_diagonal)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed embed_one embed_canonical scalarOne subst_embed subst_scalarOne)
open RationalMonicAction (action subst_action constant_action)
open RationalMonicConstant (constant shape unit_norm)
open RationalMonicReadback (first_cell)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalPolynomialGaussianEmbedding (coefficients coefficient_lookup subst_coefficients)
open RationalScalarRows (rows row_value subst_rows)
open RationalSquareComposition (same subst_same mul subst_mul get refl trans compose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F A m : PTm n}

private theorem recover {T i : PTm n}
    (h : Γ ⊢[PRAAx] same (action F A m)
      (mul (diagonal (embed scalarOne) m m) (action F (rows T m) m) m) m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients T m) i ≐ entry (scalarRows A m) i := by
  have hs := slot_range m i hi
  have hm := le_trans (Common.one_le_succ i) hi
  have eq := (get h hs hm).eqTrans ((RationalScalarComposition.left _ _ _ _ _ hs hm).eqTrans
    (qmul_congr embed_one (first_cell F (rows T m) m i hi)))
  have read := (row_value A m i hi).eqTrans ((first_cell F A m i hi).eqSymm.eqTrans
    (eq.eqTrans ((qmul_commutative _ _).eqTrans (qmul_one_right _ (embed_canonical _)))))
  exact (coefficient_lookup _ _ _ hi).eqTrans ((RationalScalarRows.read T m i hi).eqSymm.eqTrans
    ((row_value (rows T m) m i hi).eqTrans read.eqSymm))

private theorem recover_table {T : PTm n}
    (h : Γ ⊢[PRAAx] same (action F A m)
      (mul (diagonal (embed scalarOne) m m) (action F (rows T m) m) m) m) :
    Γ ⊢[PRAAx] coefficients T m ≐ scalarRows A m := by
  apply sequences_equal_of_entries
  ipra_enter [hi] with [h] using [subst_same,subst_action,subst_mul,subst_rows,subst_diagonal,
    subst_embed,subst_scalarOne,subst_scalarRows,subst_coefficients]
  exact recover h hi

theorem by_one (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero) :
    Γ ⊢[PRAAx] coefficients (quotient F A (constant scalarOne m) m) m ≐ scalarRows A m := by
  let B := constant (scalarOne : PTm n) m
  let T := quotient F A B m
  have u := unit_norm prime_two hm hf
  have reg : Γ ⊢[PRAAx] RationalMonicRepresentation.regular (multiplicationMatrix F B m) m :=
    RationalFullRank.full_of_nonzero (multiplicationMatrix F B m) m u.andE₁
  have eq := equation F A B m hm len hf ha (shape scalarOne m) reg
  have diag := constant_action F B m scalarOne hm (.eqRefl _)
  have combined := compose diag (refl (action F (rows T m) m) m)
  have act := trans eq combined
  exact recover_table (F := F) (A := A) (T := T) act

theorem constant_by_one (q z : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] evaluate (coefficients (quotient F (constant q m) (constant scalarOne m) m) m) z ≐
      embed q := by
  have e := (by_one hm len hf (shape q m)).eqTrans (RationalMonicConstantRows.constant_rows q m hm)
  exact (evaluate_congr e (.eqRefl z)).eqTrans
    ((constant_evaluation (embed q) m z).eqTrans (recode_eq _ (embed_canonical q)))

#print axioms by_one
#print axioms constant_by_one

end LeanProofs.IPRA.Analysis.RationalMonicQuotient
