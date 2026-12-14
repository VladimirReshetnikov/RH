import IPRADerivations.Algebra.FiniteSeries.CoefficientMap

/-! # Descend a coefficient homomorphism through a common projection

Suppose the same projection is a homomorphism from two presentations
to a third. Any homomorphism from the first that ignores the projection
also works on the second. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def ignoresProjection (f g : PTm 2) (x y : PTm n) :=
  Fm.all (inst2 f (inst2 g (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 f (var 0) (Syn.shift x))
omit [Coefficients] in
ipra_subst ignoresProjection [Syn.subst_shift,Syn.shift_subst,subst_inst2]

omit [Coefficients] in
theorem projection_congr (f g : PTm 2) (x y A B : PTm n)
    (fix : Γ ⊢[PRAAx] ignoresProjection f g x y)
    (eq : Γ ⊢[PRAAx] inst2 g A y ≐ inst2 g B y) :
    Γ ⊢[PRAAx] inst2 f A x ≐ inst2 f B x := by
  have fac (Z : PTm n) : Γ ⊢[PRAAx] inst2 f (inst2 g Z y) x ≐ inst2 f Z x := by
    ipra_elim fix at Z using [ignoresProjection,subst_inst2]
  exact (fac A).eqSymm.eqTrans ((congrInst2 f eq (.eqRefl _)).eqTrans (fac B))

theorem descend_hom (f g : PTm 2) (q F R S p D U V l J A B t I r s x y : PTm n)
    (src : Γ ⊢[PRAAx] coeffHom g q F R S l J A B y)
    (dst : Γ ⊢[PRAAx] coeffHom g p D U V l J A B y)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S t I r s x)
    (fix : Γ ⊢[PRAAx] ignoresProjection f g x y) :
    Γ ⊢[PRAAx] coeffHom f p D U V t I r s x := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (projection_congr f g _ _ _ _ fix (dst.andE₁.eqTrans src.andE₁.eqSymm)).eqTrans hom.andE₁
  · exact (projection_congr f g _ _ _ _ fix (dst.andE₂.andE₁.eqTrans
      src.andE₂.andE₁.eqSymm)).eqTrans hom.andE₂.andE₁
  · ipra_enter with [src,dst,hom,fix] using [subst_homAdd,subst_coeffHom,subst_ignoresProjection]
    unfold homAdd
    refine Prf.eqTrans ?_ (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hom)
    exact projection_congr f g _ _ _ _ fix ((coeff_map_add g _ _ _ _ _ _ _ _ _ _ _ dst).eqTrans
      (coeff_map_add g _ _ _ _ _ _ _ _ _ _ _ src).eqSymm)
  · ipra_enter with [src,dst,hom,fix] using [subst_homMul,subst_coeffHom,subst_ignoresProjection]
    unfold homMul
    refine Prf.eqTrans ?_ (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom)
    exact projection_congr f g _ _ _ _ fix ((coeff_map_mul g _ _ _ _ _ _ _ _ _ _ _ dst).eqTrans
      (coeff_map_mul g _ _ _ _ _ _ _ _ _ _ _ src).eqSymm)

#print axioms projection_congr
#print axioms descend_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
