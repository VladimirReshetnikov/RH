import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # Compose coefficient programs with separate parameters -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coeffChain (f g : PTm 2) : PTm 2 :=
  inst2 g (inst2 f (var 0) (fstT (var 1))) (sndT (var 1))

theorem coeff_chain_at (f g : PTm 2) (A x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (coeffChain f g) A (pairT x y) ≐ inst2 g (inst2 f A x) y := by
  ipra_eval [coeffChain,subst_inst2]
  exact congrInst2 g (congrInst2 f (.eqRefl _) (fst_pair x y)) (snd_pair x y)

variable [Coefficients]

theorem coeff_chain_hom (f g : PTm 2) (Q D R S q J r s p K T U x y : PTm n)
    (a : Γ ⊢[PRAAx] coeffHom f Q D R S q J r s x)
    (b : Γ ⊢[PRAAx] coeffHom g q J r s p K T U y) :
    Γ ⊢[PRAAx] coeffHom (coeffChain f g) Q D R S p K T U (pairT x y) := by
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact (coeff_chain_at f g _ x y).eqTrans
      ((congrInst2 g a.andE₁ (.eqRefl _)).eqTrans b.andE₁)
  · exact (coeff_chain_at f g _ x y).eqTrans
      ((congrInst2 g a.andE₂.andE₁ (.eqRefl _)).eqTrans b.andE₂.andE₁)
  · ipra_enter with [a,b] using [subst_homAdd,subst_coeffHom]
    unfold homAdd
    refine (coeff_chain_at f g _ _ _).eqTrans ?_
    refine (congrInst2 g (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ a) (.eqRefl _)).eqTrans ?_
    exact (coeff_map_add g _ _ _ _ _ _ _ _ _ _ _ b).eqTrans
      (sum_congr _ _ (coeff_chain_at f g _ _ _).eqSymm (coeff_chain_at f g _ _ _).eqSymm)
  · ipra_enter with [a,b] using [subst_homMul,subst_coeffHom]
    unfold homMul
    refine (coeff_chain_at f g _ _ _).eqTrans ?_
    refine (congrInst2 g (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ a) (.eqRefl _)).eqTrans ?_
    exact (coeff_map_mul g _ _ _ _ _ _ _ _ _ _ _ b).eqTrans
      (mul_pair_congr _ _ _ _ (coeff_chain_at f g _ _ _).eqSymm (coeff_chain_at f g _ _ _).eqSymm)

theorem coeff_chain_scale_at (f g : PTm 2) (Q D q J p K x y i : PTm n)
    (h : Γ ⊢[PRAAx] homScale f Q D q J x i i)
    (k : Γ ⊢[PRAAx] homScale g q J p K y i i) :
    Γ ⊢[PRAAx] homScale (coeffChain f g) Q D p K (pairT x y) i i := by
  unfold homScale
  ipra_enter with [h,k] using [subst_homScale,subst_inst2,subst_coeffScale]
  refine (coeff_chain_at _ _ _ _ _).eqTrans ?_
  refine (congrInst2 g (coeff_map_scale _ _ _ _ _ _ _ _ _ h) (.eqRefl _)).eqTrans ?_
  exact (coeff_map_scale _ _ _ _ _ _ _ _ _ k).eqTrans
    (scalar_right_congr _ _ _ (coeff_chain_at _ _ _ _ _).eqSymm)

theorem coeff_chain_scale (f g : PTm 2) (Q D q J p K x y : PTm n)
    (a : Γ ⊢[PRAAx] homNatScale f Q D q J x)
    (b : Γ ⊢[PRAAx] homNatScale g q J p K y) :
    Γ ⊢[PRAAx] homNatScale (coeffChain f g) Q D p K (pairT x y) := by
  unfold homNatScale at *
  apply Prf.allI
  simp only [Syn.shift,subst_pairT]
  exact coeff_chain_scale_at _ _ _ _ _ _ _ _ _ _ _ a.allOpen b.allOpen

#print axioms coeff_chain_scale_at
#print axioms coeff_chain_at
#print axioms coeff_chain_hom
#print axioms coeff_chain_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
