import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerProduct

/-! When the global correction elements are one, only the uncorrected
Gram action remains. Local gamma and volume fees can still vary by
prime and embedding. No auxiliary power or change of basis is needed
to use that action, even when the auxiliary dimension is positive. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.RationalMonicNeutral

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalGaussianEmbedding (scalarOne embed_one)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalMonicPowerProduct (matrix element shaped)
open RationalMonicAction (action subst_action)
open RationalCompanionMatrix (unit subst_unit)
open RationalSquareComposition (same sameRow mul lift compose trans symm refl lift_product
  subst_same subst_mul subst_lift)
open RationalMonicRepresentation (represented)
open RationalMonicPowerAction (unit_matrix cells)
open RationalWeightedPower (subst_operator)
open RationalMonicConstant (constant)
open RationalWeightedPower (operator)
open RationalMonicIteration (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right (A m : PTm n) :
    Γ ⊢[PRAAx] same (mul (lift A m) (lift (unit m) m) m) (lift A m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] using [subst_mul,subst_lift,subst_unit]
  exact RationalCompanionMatrix.identity _ _ _ _ hi hj

theorem constant_one (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (action F (constant scalarOne m) m) (lift (unit m) m) m := by
  have e := RationalMonicAction.start F F m scalarOne hm
  unfold RationalMonicAction.power at e
  ipra_rw [RationalMonicIteration.start F F m scalarOne,embed_one] at e using
    [subst_same,subst_action,GaussianScalarDiagonalDeterminant.subst_diagonal]
  exact trans e (symm (unit_matrix m))

def fixed (A m j : PTm n) := same (lift (operator A m j) m) (lift (unit m) m) m
ipra_subst fixed [subst_same,subst_unit,subst_lift,subst_operator]

private def schema (A m j : PTm n) := cells (lift (operator A m j) m) (lift (unit m) m) m
private theorem schema_eq (A m j : PTm n) : formula (schema A m j) = fixed A m j := rfl

private theorem step (A m j : PTm n) (h : Γ ⊢[PRAAx] same (lift A m) (lift (unit m) m) m)
    (ih : Γ ⊢[PRAAx] fixed A m j) : Γ ⊢[PRAAx] fixed A m (succ j) := by
  unfold fixed at ih ⊢
  have e := trans (lift_product (operator A m j) A m) (compose ih h)
  unfold operator
  ipra_rw [RationalDeterminantIteration.advance A m scalarOne j] using [subst_same,subst_lift,subst_unit]
  exact trans e (right (unit m) m)

theorem power (A m u : PTm n) (h : Γ ⊢[PRAAx] same (lift A m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] fixed A m u := by
  let S := schema (Syn.shift A) (Syn.shift m) (var 0)
  have all : Γ ⊢[PRAAx] .all (formula S) := by
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,schema_eq,subst_fixed,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold fixed operator
      ipra_rw [RationalDeterminantIteration.start A m scalarOne] using [subst_same,subst_lift,subst_unit]
      exact refl (lift (unit m) m) m
    · simp only [S,schema_eq,subst_fixed,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [h] using [subst_same,subst_lift,subst_unit]
      exact step _ _ _ h ih
  ipra_elim all at u using [S,schema_eq]

theorem neutral (F D G Z m u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (g : Γ ⊢[PRAAx] same (action F G m) (lift (unit m) m) m)
    (z : Γ ⊢[PRAAx] same (action F Z m) (lift (unit m) m) m) :
    Γ ⊢[PRAAx] same (lift (matrix F D G Z m u) m) (lift (multiplicationMatrix F D m) m) m := by
  have a := trans (represented F G m hm hf hg) g
  have id := power (multiplicationMatrix F G m) m u a
  have law := RationalMonicPowerAction.powered F G m u hm len hf hg
  unfold fixed at id
  unfold RationalMonicPowerAction.law at law
  have gamma := trans law id
  have d := symm (represented F D m hm hf hd)
  have act := RationalMonicAction.product F D (iterate F G m scalarOne u) m hm len hf
  have mid := trans (trans act (compose d gamma)) (right (multiplicationMatrix F D m) m)
  have rest := RationalMonicAction.product F (productRemainder F D (iterate F G m scalarOne u) m) Z m hm len hf
  have outer := trans (trans rest (compose mid z)) (right (multiplicationMatrix F D m) m)
  have matrixEq := represented F (element F D G Z m u) m hm hf (shaped F D G Z m u)
  exact trans matrixEq outer

#print axioms constant_one
#print axioms neutral

end LeanProofs.IPRA.Analysis.RationalMonicNeutral
