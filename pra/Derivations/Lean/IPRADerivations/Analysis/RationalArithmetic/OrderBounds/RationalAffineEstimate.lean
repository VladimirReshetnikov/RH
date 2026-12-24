import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # Error propagation in an affine recurrence

At each step h' ≤ c h + e, the actual coefficient c multiplies
the principal term. Only the accumulated error is multiplied by
the upper bound a ≥ max(1,c). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineEstimate

open_ipra
open RationalAlgebra (multiply_monotone_right multiply_associative multiply_add add_associative add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive transitive)
open RationalArithmetic (add multiply subst_add subst_multiply multiply_monotone)
open RationalDivision (multiply_zero_right rationalEq_add_zero_left rationalEq_add_zero_right
  rationalEq_multiply_one_left rationalEq_symm)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne subst_scalarZero)
open RationalNaturalProducts (multiply_interchange)
open RationalOrderLaws (rationalLE_add_nonneg rationalLE_mul_nonneg
  rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right positive_nonneg)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero scalar_one_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h h' H p g s c a e : PTm n}

def step (h h' c a e : PTm n) :=
  rationalLE scalarZero c ⋏ rationalLE c a ⋏ rationalLE scalarOne a ⋏
    rationalLE scalarZero e ⋏ rationalLE h' (add (multiply c h) e)

def estimate (h H p g s : PTm n) :=
  rationalLE scalarOne g ⋏ rationalLE scalarZero s ⋏
    rationalLE h (add (multiply p H) (multiply g s))

ipra_subst step [subst_rationalLE,subst_scalarZero,subst_scalarOne,subst_add,subst_multiply]
ipra_subst estimate [subst_rationalLE,subst_scalarZero,subst_scalarOne,subst_add,subst_multiply]

theorem start (H : PTm n) : Γ ⊢[PRAAx] estimate H H scalarOne scalarOne scalarZero := by
  refine .andI (reflexive _) (.andI (reflexive _) ?_)
  refine rationalLE_congr (.eqRefl _) (add_congr (.eqRefl _) (multiply_zero_right _).eqSymm) ?_
  exact rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_add_zero_right _))
    (rationalLE_of_rationalEq_right (rationalEq_symm (rationalEq_multiply_one_left _)) (reflexive H))

private theorem rearrange (a b t : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b t) ≐ multiply (multiply b a) t :=
  (multiply_interchange _ _ _).eqTrans (multiply_associative _ _ _).eqSymm

theorem advance (ih : Γ ⊢[PRAAx] estimate h H p g s) (row : Γ ⊢[PRAAx] step h h' c a e) :
    Γ ⊢[PRAAx] estimate h' H (multiply p c) (multiply g a) (add s e) := by
  have hg := ih.andE₁
  have hs := ih.andE₂.andE₁
  have hc := row.andE₁
  have ha := row.andE₂.andE₂.andE₁
  have he := row.andE₂.andE₂.andE₂.andE₁
  have unit := positive_nonneg (Γ := Γ) scalar_one_positive
  have ga := rationalLE_of_rationalEq_left (rationalEq_multiply_one_left _)
    (rationalLE_mul_nonneg unit unit hg ha)
  have se := rationalLE_of_rationalEq_left (rationalEq_add_zero_left _)
    (rationalLE_add_nonneg hs he)
  refine .andI ga (.andI se (transitive row.andE₂.andE₂.andE₂.andE₂ ?_))
  have first := multiply_monotone c _ _ (nonneg_num_of_rationalLE_zero hc) ih.andE₂.andE₂
  have dist := (multiply_add (Γ := Γ) c (multiply p H) (multiply g s)).eqTrans
    (add_congr (rearrange _ _ _) (rearrange _ _ _))
  have scaled := rationalLE_congr (.eqRefl _) dist first
  have gc := multiply_monotone g _ _ (nonneg_num_of_rationalLE_zero (transitive unit hg)) row.andE₂.andE₁
  have part := multiply_monotone_right _ _ s (nonneg_num_of_rationalLE_zero hs) gc
  have last := rationalLE_of_rationalEq_left (rationalEq_multiply_one_left _)
    (multiply_monotone_right _ _ e (nonneg_num_of_rationalLE_zero he) ga)
  have up := rationalLE_add_nonneg (transitive scaled (rationalLE_add_nonneg (reflexive _) part)) last
  exact rationalLE_congr (.eqRefl _) ((add_associative _ _ _).eqTrans
    (add_congr (.eqRefl _) (multiply_add _ _ _).eqSymm)) up

#print axioms start
#print axioms advance

end LeanProofs.IPRA.Analysis.RationalAffineEstimate
