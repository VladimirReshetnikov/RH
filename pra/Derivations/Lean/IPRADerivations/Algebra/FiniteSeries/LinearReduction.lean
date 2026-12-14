import IPRADerivations.Algebra.FiniteSeries.AdditiveReduction
import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.LinearRetraction

/-! # Linear maps across moduli

Bundle preservation of zero, addition and natural scalars.
These maps compose in the order of the coefficient programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def linearReduction (f : PTm 2) (Q D p I x : PTm n) :=
  additiveReduction f Q D p I x ⋏ homNatScale f Q D p I x
omit [Coefficients] in
ipra_subst linearReduction [subst_additiveReduction,subst_homNatScale]

theorem linear_reduction_of_hom (f : PTm 2) (Q D R S p I r s x : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (scal : Γ ⊢[PRAAx] homNatScale f Q D p I x) :
    Γ ⊢[PRAAx] linearReduction f Q D p I x :=
  .andI (.andI hom.andE₁ hom.andE₂.andE₂.andE₁) scal

theorem linear_reduction_of_return (f g : PTm 2) (q D R S J r s x y : PTm n)
    (lin : Γ ⊢[PRAAx] coeffLinear f g q D R S J r s x y)
    (scal : Γ ⊢[PRAAx] homNatScale g q J q D y) :
    Γ ⊢[PRAAx] linearReduction g q J q D y :=
  .andI (.andI lin.andE₁ lin.andE₂.andE₁) scal

theorem linear_reduction_add (f : PTm 2) (Q D p I x A B : PTm n)
    (a : Γ ⊢[PRAAx] linearReduction f Q D p I x) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd Q D A B) x ≐ coeffAdd p I (inst2 f A x) (inst2 f B x) :=
  additive_reduction_at _ _ _ _ _ _ _ _ a.andE₁

theorem linear_reduction_scale (f : PTm 2) (Q D p I x i A : PTm n)
    (a : Γ ⊢[PRAAx] linearReduction f Q D p I x) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D i A) x ≐ coeffScale p I i (inst2 f A x) :=
  coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ _ a.andE₂)

theorem linear_reduction_chain (f g : PTm 2) (Q D q J p K x y : PTm n)
    (a : Γ ⊢[PRAAx] linearReduction f Q D q J x)
    (b : Γ ⊢[PRAAx] linearReduction g q J p K y) :
    Γ ⊢[PRAAx] linearReduction (coeffChain f g) Q D p K (pairT x y) := by
  refine .andI (.andI ?_ ?_) (coeff_chain_scale _ _ _ _ _ _ _ _ _ _ a.andE₂ b.andE₂)
  · exact (coeff_chain_at f g _ x y).eqTrans
      ((congrInst2 g a.andE₁.andE₁ (.eqRefl _)).eqTrans b.andE₁.andE₁)
  · ipra_enter with [a,b] using [subst_homAdd,subst_linearReduction]
    unfold homAdd
    refine (coeff_chain_at f g _ _ _).eqTrans ?_
    refine (congrInst2 g (linear_reduction_add f _ _ _ _ _ _ _ a) (.eqRefl _)).eqTrans ?_
    exact (linear_reduction_add g _ _ _ _ _ _ _ b).eqTrans
      (sum_congr _ _ (coeff_chain_at f g _ _ _).eqSymm (coeff_chain_at f g _ _ _).eqSymm)

#print axioms linear_reduction_of_hom
#print axioms linear_reduction_of_return
#print axioms linear_reduction_add
#print axioms linear_reduction_scale
#print axioms linear_reduction_chain

end LeanProofs.IPRA.Algebra.FiniteSeries
