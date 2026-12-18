import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnit

/-! A full-rank multiplication matrix yields explicit coefficients
passing the scalar norm's own inverse test. No splitting, embedding
count, or prior inverse polynomial is required. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseCheck

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bounded_reflection formula)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarIdentityDeterminant (identityTable)
open GaussianTranslatedNonconstant (recode_congr subst_recode)
open RationalMonicScalarNorm (embeddedMatrix multiplicationMatrix inverseCheck agreementBit agreementSyntax)
open RationalMonicSplitProduct (productRemainder)
open RationalScalarRows (rows shaped)
open RationalMonicAction (action)
open RationalColumnComposition (first join restrict)
open RationalCompanionMatrix (unit)
open RationalSquareComposition (same sameRow lift mul)
open RationalMonicRepresentation (regular represented inverse first_column solved)
open RationalFullRankSolver (solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem accepted (A B m : PTm n) (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] agreementBit A B m ≐ one := by
  have e : Γ ⊢[PRAAx] formula (agreementSyntax A B m) := by
    simp only [agreementSyntax,formula]
    ipra_enter [hi,hj] with [h] using [subst_recode,subst_cell]
    exact recode_congr (RationalSquareComposition.get h hi hj)
  apply (bounded_reflection (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,m]).iffMpr
  simpa only [agreementSyntax,formula,Fm.subst_all,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_recode,
    subst_cell,Syn.subst_var,Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using e

theorem product (A B m : PTm n) : Γ ⊢[PRAAx] same (matrixProduct A B m) (mul A B m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [GaussianRationalMatrixFiniteSums.subst_matrixProduct]
  exact (product_lookup _ _ _ _ _ hi hj).eqTrans (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm

def witness (F G m : PTm n) := rows (inverse (multiplicationMatrix F G m) m) m
def result (F G m : PTm n) := action F (productRemainder F G (witness F G m) m) m

theorem fixes (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (h : Γ ⊢[PRAAx] regular (multiplicationMatrix F G m) m) :
    Γ ⊢[PRAAx] first (result F G m) (lift (unit m) m) m := by
  let A := multiplicationMatrix F G m
  let T := solve A (unit m) m
  let Y := action F (witness F G m) m
  have changeMap := RationalSquareComposition.compose (RationalSquareComposition.symm (represented F G m hm hf hg))
    (RationalSquareComposition.refl Y m)
  have firstMap := RationalColumnComposition.compose (lift A m) (first_column (Γ := Γ) F T m)
  exact join (restrict (RationalMonicAction.product F G (witness F G m) m hm len hf))
    (join (restrict changeMap) (join firstMap (restrict (solved A m h))))

theorem check (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (h : Γ ⊢[PRAAx] regular (multiplicationMatrix F G m) m) :
    Γ ⊢[PRAAx] inverseCheck F G (witness F G m) m ≐ one := by
  let Y := witness F G m
  have id := RationalMonicUnit.identity F (productRemainder F G Y m) m (fixes F G m hm len hf hg h)
  have comp := RationalSquareComposition.compose (represented F G m hm hf hg)
    (represented F Y m hm hf (shaped _ _))
  have act := RationalSquareComposition.symm (RationalMonicAction.product F G Y m hm len hf)
  exact accepted _ _ _ (RationalSquareComposition.trans (product (embeddedMatrix F G m) (embeddedMatrix F Y m) m)
    (RationalSquareComposition.trans comp (RationalSquareComposition.trans act id)))

#print axioms fixes
#print axioms check

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseCheck

namespace LeanProofs.IPRA.Analysis.RationalMonicInverseCheck

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseCheck
  (accepted product witness result fixes check)

end LeanProofs.IPRA.Analysis.RationalMonicInverseCheck
