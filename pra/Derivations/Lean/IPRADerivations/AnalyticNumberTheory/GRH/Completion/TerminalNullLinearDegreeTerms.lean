import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreePaired

/-! For a finite family of scalars and a radix word, multiply the
scalar exponential coefficients indexed by its successive digits. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open GaussianScalarExponentialDiagonal (coefficient subst_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digitValue (f : PTm 2) (x b e i : PTm n) :=
  GaussianScalarExponentialDiagonal.coefficient (inst2 f i x) (dg b i e)
ipra_subst digitValue [GaussianScalarExponentialDiagonal.subst_coefficient,subst_inst2,dg,pw,subst_ap2]

def exponentialDigit (f : PTm 2) : PTm 2 :=
  let v := sndT (var 1)
  digitValue f (fstT (var 1)) (fstT v) (sndT v) (var 0)

def exponentialWord (f : PTm 2) (x b N e : PTm n) :=
  qprod (exponentialDigit f) N (pairT x (pairT b e))
ipra_subst exponentialWord [subst_qprod]

theorem exponential_digit_at (f : PTm 2) (x b e i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exponentialDigit f) i (pairT x (pairT b e)) ≐
      GaussianScalarExponentialDiagonal.coefficient (inst2 f i x) (dg b i e) := by
  change Γ ⊢[PRAAx] _ ≐ digitValue f x b e i
  ipra_eval [exponentialDigit,subst_digitValue]

theorem exponential_word_next (f : PTm 2) (x b N e : PTm n) :
    Γ ⊢[PRAAx] exponentialWord f x b (succ N) e ≐
      GaussianRationalHorner.qmul (exponentialWord f x b N e)
        (GaussianScalarExponentialDiagonal.coefficient (inst2 f N x) (dg b N e)) :=
  (GaussianRationalFiniteProduct.product_succ _ _ _).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (exponential_digit_at _ _ _ _ _))

#print axioms exponential_digit_at
#print axioms exponential_word_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
