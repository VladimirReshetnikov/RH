import IPRADerivations.Foundations.WeightedFibers

/-! # Testing the weights of bounded fibers

Testing each fiber against b gives the same total as testing each
original weight against b evaluated at its image. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open NaturalGram (dot terms_at sum_columns column_dot)
open FamilyComposition (mapFamily map_family_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem routed_column_dot (f g b : PTm 2) (N j x y z : PTm n)
    (hj : Γ ⊢[PRAAx] lt (inst2 g j y) N) :
    Γ ⊢[PRAAx] dot b (colB (routed f g)) N z (pairT j (pairT x y)) ≐
      inst2 f j x * inst2 b (inst2 g j y) z := by
  unfold dot
  refine Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_)
    (congrMul (.eqRefl _) (sum_delta b (x := z) hj))
  ipra_enter [_hi] using [subst_inst2]
  ipra_rw [terms_at,Fubini.col_pt,routed_at,delta_at]
  exact (mul_comm _ _).eqTrans ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))

theorem fiber_dot (f g b : PTm 2) (N J x y z : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N))) :
    Γ ⊢[PRAAx] dot b (oB (routed f g)) N z (pairT J (pairT x y)) ≐
      dot f (mapFamily b g) J x (pairT z y) := by
  refine (sum_columns _ _ _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hj]
  refine (column_dot _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (terms_at _ _ _ _ _).eqSymm)
  exact (routed_column_dot _ _ _ _ _ _ _ _ (fit.allOpen.wk.impE hj)).eqTrans
    (congrMul (.eqRefl _) (map_family_at _ _ _ _ _).eqSymm)

#print axioms fiber_dot

end LeanProofs.IPRA.Foundations.NaturalHistogram
