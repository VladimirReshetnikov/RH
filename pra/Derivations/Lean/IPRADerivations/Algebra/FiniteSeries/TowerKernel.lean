import IPRADerivations.Algebra.FiniteSeries.TowerLinear

/-! # An explicit quotient in a ramified tower

Suppose X^D = pU and UV = 1. For I ≤ D, each low coefficient pHⱼ
contributes X^(D−I) V X^j Hⱼ to the quotient by X^I. The remaining
coefficients contribute the tail with its exponents shifted down by I.
This computation needs neither cancellation by X nor unique coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerQuotient (q F R S X D I V A H : PTm n) :=
  coeffAdd q F
    (coeffMul q F R S (coeffPower q F R S X (monus D I))
      (coeffMul q F R S V (towerEval q F R S X I H)))
    (towerTail q F R S X I (monus D I) A)
omit [Coefficients] in
ipra_subst towerQuotient [subst_coeffAdd,subst_coeffMul,subst_coeffPower,subst_towerEval,subst_towerTail]

private theorem tower_low (q F R S X p D I U V H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hI : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S) :
    let mul := coeffMul q F R S
    let pow := coeffPower q F R S X
    let Y := towerEval q F R S X I H
    Γ ⊢[PRAAx] mul (pow I) (mul (pow (monus D I)) (mul V Y)) ≐ coeffScale q F p Y := by
  have prod := (coeff_power_add q F R S X I (monus D I) hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le hI).eqSymm).eqTrans root)
  refine (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (mul_pair_congr _ _ _ _ prod (.eqRefl _)).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine scalar_right_congr _ _ _ ((coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_)
  exact (mul_pair_congr _ _ _ _ inv (.eqRefl _)).eqTrans (tower_eval_unit _ _ _ _ _ _ _ hq hF hR)

theorem tower_eval_congr (q F R S : PTm n) {X Y D E A B : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ Y) (hD : Γ ⊢[PRAAx] D ≐ E) (hA : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] towerEval q F R S X D A ≐ towerEval q F R S Y E B := by
  ipra_rw [hX,hD,hA] using [subst_towerEval]

theorem tower_kernel (q F R S X p D I U V A H : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hI : Γ ⊢[PRAAx] le I D)
    (root : Γ ⊢[PRAAx] coeffPower q F R S X D ≐ coeffScale q F p U)
    (inv : Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift p) (entry (Syn.shift H) (var 0)))) :
    Γ ⊢[PRAAx] towerEval q F R S X D A ≐
      coeffMul q F R S (coeffPower q F R S X I) (towerQuotient q F R S X D I V A H) := by
  have pos := le_trans Common.one_le_two hq
  have split := tower_eval_congr q F R S (.eqRefl X) (eq_add_of_le hI) (.eqRefl A)
  refine split.eqTrans ((tower_eval_split _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  refine Prf.eqTrans (sum_congr _ _ ?_ (.eqRefl _)) (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm
  exact (tower_eval_scale_rows _ _ _ _ _ _ _ _ _ pos hF low).eqTrans
    (tower_low _ _ _ _ _ _ _ _ _ _ _ hq hF hR hI root inv).eqSymm

theorem tower_quotient_zero (q F R S X D I V A H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) (hI : Γ ⊢[PRAAx] le I D)
    (hA : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift D) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift A) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift F)))
    (hH : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶
      coeffScale (Syn.shift q) (Syn.shift F) one (entry (Syn.shift H) (var 0)) ≐
        coeffZero (Syn.shift q) (Syn.shift F))) :
    Γ ⊢[PRAAx] towerQuotient q F R S X D I V A H ≐ coeffZero q F := by
  have bound := le_congr (eq_add_of_le hI) (.eqRefl _) (le_refl _)
  have tail := tower_tail_vanish q F R S X I (monus D I) D A hq hF bound hA
  refine Prf.eqTrans (sum_congr _ _ ?_ tail) (empty_add_empty _ _)
  have z := (mul_pair_congr q F R S (.eqRefl V) (tower_eval_vanish q F R S X I H hq hF hH)).eqTrans
    (empty_product _ _ _ _ _)
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) z).eqTrans (empty_product _ _ _ _ _)

#print axioms tower_eval_congr
#print axioms tower_kernel
#print axioms tower_quotient_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
