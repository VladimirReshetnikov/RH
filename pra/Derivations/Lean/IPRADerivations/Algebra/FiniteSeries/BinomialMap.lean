import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Algebra.FiniteSeries.ScalarMap

/-! # Transport binomial convolution along a coefficient map

The source and target programs may differ. Each of the two
coefficient identities is needed only up to the requested order. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mappedPrefix (f v v' : PTm 2) (x B B' m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    inst2 f (inst2 v (var 0) (Syn.shift B)) (Syn.shift x) ≐ inst2 v' (var 0) (Syn.shift B'))
ipra_subst mappedPrefix [subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem mapped_prefix_at {f v v' : PTm 2} {x B B' m i : PTm n}
    (h : Γ ⊢[PRAAx] mappedPrefix f v v' x B B' m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 f (inst2 v i B) x ≐ inst2 v' i B' := by
  ipra_elim h at i with [hi] using [mappedPrefix,subst_inst2]

variable [Coefficients] [ModularCoefficients]

theorem coeff_map_scaled_product (f : PTm 2) (Q D R S q J r s x m A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffScale Q D m (coeffMul Q D R S A B)) x ≐
      coeffScale q J m (coeffMul q J r s (inst2 f A x) (inst2 f B x)) := by
  have prod := coeff_map_mul f _ _ _ _ _ _ _ _ _ A B hom
  refine (coeff_map_scale_of_one f _ _ _ _ _ _ _ _ _ _ _ hQ hq hom ?_).eqTrans (scalar_right_congr _ _ _ prod)
  refine (congrInst2 f (one_product _ _ _ _ _ _ hQ) (.eqRefl _)).eqTrans ?_
  exact prod.eqTrans ((scalar_right_congr _ _ _ prod).eqTrans (one_product _ _ _ _ _ _ hq)).eqSymm

theorem coeff_map_binomial_of_hom (f u v u' v' : PTm 2) (Q D R S q J r s x A B A' B' m : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (ha : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 u (var 0) (Syn.shift A)) (Syn.shift x) ≐ inst2 u' (var 0) (Syn.shift A')))
    (hb : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 v (var 0) (Syn.shift B)) (Syn.shift x) ≐ inst2 v' (var 0) (Syn.shift B'))) :
    Γ ⊢[PRAAx] inst2 f (binomialConvolution u v Q D R S A B m) x ≐
      binomialConvolution u' v' q J r s A' B' m := by
  unfold binomialConvolution
  change Γ ⊢[PRAAx] mappedPrefix f v v' x B B' m at hb
  refine coeff_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [hi] with [hQ,hq,hom,hb] using [subst_coeffHom,subst_crossData,subst_mappedPrefix]
  ipra_scope i sh Δ shifting [m]
  refine (congrInst2 f (binomial_cross_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine (coeff_map_scaled_product f _ _ _ _ _ _ _ _ _ _ _ _ hQ hq hom).eqTrans (scalar_right_congr _ _ _ ?_)
  exact mul_pair_congr _ _ _ _
    (ha.allOpen.wk.impE (Common.le_of_lt_succ hi)) (mapped_prefix_at hb (Common.monus_le_self m' i))

#print axioms coeff_map_scaled_product
#print axioms coeff_map_binomial_of_hom

end LeanProofs.IPRA.Algebra.FiniteSeries
