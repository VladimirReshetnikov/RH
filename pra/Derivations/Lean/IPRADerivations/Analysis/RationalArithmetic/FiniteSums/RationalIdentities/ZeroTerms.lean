import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.InductTactics

/-! # A finite sum of zero rational terms is zero -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSumZero

open_ipra
open RationalArithmetic (add)
open RationalNormalForm (wellFormed)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGaussianRealPart (rational_sum_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_zero_right (x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] add x scalarZero ≐ x :=
  (RationalDivision.add_zero_right x).eqTrans (RationalNormalForm.normalize_fixed_point x hx)

theorem sum_of_zero (P : PTm 2) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 P (var 0) (Syn.shift y) ≐ scalarZero)) :
    Γ ⊢[PRAAx] sum P N y ≐ scalarZero := by
  ipra_induct_upto N using [subst_sum,subst_scalarZero]
  · exact rational_sum_zero _ _
  · ipra_step [ih,hi] using [subst_sum,subst_scalarZero]
    exact (RationalFiniteSum.sum_succ _ _ _).eqTrans
      ((RationalAlgebra.add_congr (.eqRefl _) (h.allOpen.wk.wk.impE hi)).eqTrans
        ((add_zero_right _ (RationalFiniteSum.sum_well_formed _ _ _)).eqTrans ih))

#print axioms add_zero_right
#print axioms sum_of_zero

end LeanProofs.IPRA.Analysis.RationalSumZero
