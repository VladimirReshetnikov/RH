import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.MonomialScaleMap
import IPRADerivations.Algebra.FiniteSeries.MapActionSum
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Mapping an evaluated polynomial in a monic packet

A homomorphism acts by changing the evaluation point. To undo the map,
it suffices to recover the individual powers by an additive map compatible
with natural scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}


theorem map_monic_eval [ModularCoefficients] (f : PTm 2) (q D R S J r s X A F x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (packedEval q D R S X F A) x ≐
      packedEval q J r s (inst2 f X x) F A := by
  refine coeff_map_sum f packedEvalTerm packedEvalTerm _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hq,hD,hR,hJ,hr,hom] using [subst_crossData,subst_inst2,subst_coeffHom,pw]
  refine (congrInst2 f (monic_eval_term _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scaled_power f _ _ _ _ _ _ _ _ _ _ _ _ hq hD hR hq hJ hr hom).eqTrans
    (monic_eval_term _ _ _ _ _ _ _).eqSymm

def powerRead (φ : PTm 2) (q D R S J r s X Y F y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶
      inst2 φ (coeffPower (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s)
        (Syn.shift Y) (var 0)) (Syn.shift y) ≐
      coeffPower (Syn.shift q) (Syn.shift D) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (var 0))
omit [Coefficients] in
ipra_subst powerRead [subst_inst2,subst_coeffPower,Syn.subst_shift,Syn.shift_subst]

theorem additive_monic_eval (φ : PTm 2) (q D R S J r s X Y A F y : PTm n)
    (add : Γ ⊢[PRAAx] coeffAdditive φ q J D y)
    (scale : Γ ⊢[PRAAx] homNatScale φ q J q D y)
    (rows : Γ ⊢[PRAAx] powerRead φ q D R S J r s X Y F y) :
    Γ ⊢[PRAAx] inst2 φ (packedEval q J r s Y F A) y ≐ packedEval q D R S X F A := by
  unfold powerRead at rows
  refine map_additive_sum φ packedEvalTerm packedEvalTerm _ _ _ _ _ _ _ add ?_
  ipra_enter [hi] with [scale] using [subst_crossData,subst_homNatScale]
  refine (congrInst2 φ (monic_eval_term _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (monic_eval_term _ _ _ _ _ _ _).eqSymm)
  exact (coeff_map_scale φ _ _ _ _ _ _ _ _ (hom_nat_scale_at φ _ _ _ _ _ _ scale)).eqTrans
    (scalar_right_congr _ _ _ (rows.allOpen.wk.impE hi))

theorem monic_retract [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] (f j : PTm 2) (q D R S J r s x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hJ : Γ ⊢[PRAAx] le one J)
    (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S q J r s x)
    (add : Γ ⊢[PRAAx] coeffAdditive j q J D y)
    (scale : Γ ⊢[PRAAx] homNatScale j q J q D y)
    (rows : Γ ⊢[PRAAx] powerRead j q D R S J r s (basis q D one)
      (inst2 f (basis q D one) x) D y) :
    Γ ⊢[PRAAx] coeffRetraction f j q D x y := by
  unfold coeffRetraction
  ipra_enter [fixed] with [hq,hD,hR,hJ,hr,hom,add,scale,rows] using [subst_inst2,subst_coeffScale,
    subst_coeffHom,subst_coeffAdditive,subst_homNatScale,subst_powerRead,
    subst_basis,pw]
  ipra_scope A sh Δ shifting [q,D,R,S]
  have self := (monic_eval_self q' D' R' S' A hq hD hR).eqTrans fixed
  refine (congrInst2 j (congrInst2 f self.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (congrInst2 j (map_monic_eval f _ _ _ _ _ _ _ _ _ _ _ hq
    (le_trans Common.one_le_two hD) hR hJ hr hom) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ self
  exact additive_monic_eval j _ _ _ _ _ _ _ _ _ _ _ _ add scale rows

#print axioms map_monic_eval
#print axioms additive_monic_eval
#print axioms monic_retract

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
