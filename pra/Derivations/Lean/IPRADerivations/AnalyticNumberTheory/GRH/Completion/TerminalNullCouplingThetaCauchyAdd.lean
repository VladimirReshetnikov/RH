import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldAdd

/-! Addition and scalar multiplication of the left series pass through
the Cauchy product. Only the coefficients through the requested degree
need to satisfy the corresponding identities. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cauchy_add (f g u h : PTm 2) (q F R S x y z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ sumVector (Syn.shift q) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] cauchy u h q F R S z w m ≐
      sumVector q F (cauchy f h q F R S x w m) (cauchy g h q F R S y w m) := by
  unfold cauchy
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [cross_at u h,cross_at f h,cross_at g h,hs.allOpen.wk.impE hi]
    using [subst_monicMul,subst_sumVector]
  exact add_mul_vec _ _ _ _ _ _ _ hq

theorem cauchy_scale (f u h : PTm 2) (q F R S a x z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ scalarVector (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] cauchy u h q F R S z w m ≐ scalarVector q F a (cauchy f h q F R S x w m) := by
  unfold cauchy
  refine .eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [cross_at u h,cross_at f h,hs.allOpen.wk.impE hi] using [subst_monicMul,subst_scalarVector]
  exact (monic_scalar_left _ _ _ _ _ _ _ hq).eqSymm

#print axioms cauchy_add
#print axioms cauchy_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
