import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.NaturalHistogram

/-! # Product of weights over one fiber

Use the same indicator as the histogram count. A weight outside
the fiber contributes one even if the weight itself is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def factor (g w : PTm 2) : PTm 2 :=
  pw (inst2 w (var 0) (sndT (var 1))) (rowB (hits g))

def fiberProduct (g w : PTm 2) (J y u : PTm n) :=
  ap2 (prodF (factor g w)) J (pairT u y)

ipra_subst fiberProduct [subst_ap2,subst_pairT]

theorem fiberProduct_zero (g w : PTm 2) (y u : PTm n) :
    Γ ⊢[PRAAx] fiberProduct g w zero y u ≐ one :=
  prod_zero _ _

theorem fiberProduct_succ (g w : PTm 2) (J y u : PTm n) :
    Γ ⊢[PRAAx] fiberProduct g w (succ J) y u ≐
      fiberProduct g w J y u * pw (inst2 w J y) (eqb (inst2 g J y) u) := by
  refine (prod_succ (factor g w) J (pairT u y)).eqTrans (congrMul (.eqRefl _) ?_)
  simp only [factor,pw,subst_ap2,subst_inst2,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 powF (indicator_at g u J y) (congrInst2 w (.eqRefl J) (snd_pair u y))

variable {g : PTm 2} {J y u : PTm n}

theorem fiberProduct_take (w : PTm 2) (hit : Γ ⊢[PRAAx] inst2 g J y ≐ u) :
    Γ ⊢[PRAAx] fiberProduct g w (succ J) y u ≐ fiberProduct g w J y u * inst2 w J y := by
  refine (fiberProduct_succ g w J y u).eqTrans (congrMul (.eqRefl _) ?_)
  exact (congrAp2 powF (eqb_of_eq hit) (.eqRefl _)).eqTrans (pw_one _)

theorem fiberProduct_skip (w : PTm 2) (miss : Γ ⊢[PRAAx] neg (inst2 g J y ≐ u)) :
    Γ ⊢[PRAAx] fiberProduct g w (succ J) y u ≐ fiberProduct g w J y u := by
  have unit := (congrAp2 powF (eqb_of_ne miss) (.eqRefl (inst2 w J y))).eqTrans (pw_zero _)
  exact (fiberProduct_succ g w J y u).eqTrans
    ((congrMul (.eqRefl _) unit).eqTrans (Common.mul_one_right _))

#print axioms subst_fiberProduct
#print axioms fiberProduct_zero
#print axioms fiberProduct_succ
#print axioms fiberProduct_take
#print axioms fiberProduct_skip

end LeanProofs.IPRA.Foundations.NaturalHistogram
