import IPRADerivations.Algebra.FiniteSeries.CoefficientMap

/-! # The composite of two coefficient homomorphisms

For two-argument bodies `f` and `g`, `composeBody f g` is the body
`(A, (x, y)) ↦ g (f A x) y`. If `f` is a coefficient homomorphism from the
packet `(Q, D, R, S)` to `(p, I, r, s)` with data `x`, and `g` one from
`(p, I, r, s)` to `(p', I', r', s')` with data `y`, then `composeBody f g` is a
coefficient homomorphism from `(Q, D, R, S)` to `(p', I', r', s')` with data
`pairT x y` (`coeff_hom_comp`). Every transport theorem stated for one
`coeffHom` (series, sums, powers, evaluation) then applies to a composite,
for instance to reduction modulo `p` followed by an evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(A, (x, y)) ↦ g (f A x) y`. -/
def composeBody (f g : PTm 2) : PTm 2 :=
  inst2 g (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))

omit [Coefficients] in
theorem compose_body (f g : PTm 2) (A x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (composeBody f g) A (pairT x y) ≐ inst2 g (inst2 f A x) y := by
  ipra_eval [composeBody, subst_inst2]
  exact congrInst2 g (congrInst2 f (.eqRefl A) (fst_pair x y)) (snd_pair x y)

theorem coeff_hom_comp (f g : PTm 2) (Q D R S p I r s p' I' r' s' x y : PTm n)
    (hf : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (hg : Γ ⊢[PRAAx] coeffHom g p I r s p' I' r' s' y) :
    Γ ⊢[PRAAx] coeffHom (composeBody f g) Q D R S p' I' r' s' (pairT x y) := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (compose_body f g _ x y).eqTrans ((congrInst2 g hf.andE₁ (.eqRefl y)).eqTrans hg.andE₁)
  · exact (compose_body f g _ x y).eqTrans
      ((congrInst2 g hf.andE₂.andE₁ (.eqRefl y)).eqTrans hg.andE₂.andE₁)
  · ipra_enter with [hf,hg] using [subst_homAdd,subst_coeffHom]
    unfold homAdd
    refine (compose_body f g _ _ _).eqTrans ?_
    refine (congrInst2 g (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ hf) (.eqRefl _)).eqTrans ?_
    exact (coeff_map_add g _ _ _ _ _ _ _ _ _ _ _ hg).eqTrans
      (sum_congr _ _ (compose_body f g _ _ _).eqSymm (compose_body f g _ _ _).eqSymm)
  · ipra_enter with [hf,hg] using [subst_homMul,subst_coeffHom]
    unfold homMul
    refine (compose_body f g _ _ _).eqTrans ?_
    refine (congrInst2 g (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hf) (.eqRefl _)).eqTrans ?_
    exact (coeff_map_mul g _ _ _ _ _ _ _ _ _ _ _ hg).eqTrans
      (mul_pair_congr _ _ _ _ (compose_body f g _ _ _).eqSymm (compose_body f g _ _ _).eqSymm)

#print axioms compose_body
#print axioms coeff_hom_comp

end LeanProofs.IPRA.Algebra.FiniteSeries
