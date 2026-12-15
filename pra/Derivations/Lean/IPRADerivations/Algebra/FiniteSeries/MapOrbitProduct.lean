import IPRADerivations.Algebra.FiniteSeries.JetMap
import IPRADerivations.Algebra.FiniteSeries.UnitReindex

/-! # Transport finite products through a coefficient homomorphism

For orbit products, transport of one factor as a function of its
argument suffices for the whole indexed family. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_product (φ f g : PTm 2) (Q D B T q F R S c N m x y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S c)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetMap φ (Syn.shift N) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetMap φ N c (jetProduct f Q D B T N m x) ≐ jetProduct g q F R S N m y := by
  ipra_induct_upto m using [subst_jetMap,subst_jetProduct]
  · ipra_rw [jet_product_zero,jet_product_zero] using [subst_jetMap]
    exact jet_map_unit _ _ _ _ _ _ _ _ _ _ _ hom
  · ipra_step [ih,hi] with [hom] using [subst_coeffHom,subst_jetMap,subst_jetProduct]
    ipra_rw [jet_product_succ,jet_product_succ] using [subst_jetMap]
    exact (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
      (jet_mul_congr _ _ _ _ _ ih (rows.allOpen.wk2.impE hi))

def mapFactor (φ f g : PTm 2) (N c x y : PTm n) :=
  Fm.all (jetMap φ (Syn.shift N) (Syn.shift c) (inst2 f (var 0) (Syn.shift x)) ≐
    inst2 g (inst2 φ (var 0) (Syn.shift c)) (Syn.shift y))
omit [Coefficients] in
ipra_subst mapFactor [subst_jetMap,subst_inst2,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
theorem map_factor_at (φ f g : PTm 2) (N c x y z : PTm n)
    (row : Γ ⊢[PRAAx] mapFactor φ f g N c x y) :
    Γ ⊢[PRAAx] jetMap φ N c (inst2 f z x) ≐ inst2 g (inst2 φ z c) y := by
  ipra_simpa_inst [Fm.subst_eq,subst_jetMap,subst_inst2] using row.allE z

theorem jet_map_orbit (φ f g : PTm 2) (Q D B T q F R S c N m X Z x y : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D B T q F R S c)
    (img : Γ ⊢[PRAAx] inst2 φ X c ≐ Z)
    (row : Γ ⊢[PRAAx] mapFactor φ f g N c x y) :
    Γ ⊢[PRAAx] jetMap φ N c (orbitProduct f Q D B T N m X x) ≐
      orbitProduct g q F R S N m Z y := by
  refine jet_map_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ?_
  ipra_enter [_hi] with [hom,img,row] using [subst_coeffHom,subst_inst2,subst_mapFactor,subst_orbitProductData]
  refine (jet_map_congr _ _ _ (orbit_row_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine (map_factor_at _ _ _ _ _ _ _ _ row).eqTrans (Prf.eqTrans ?_
    (orbit_row_at _ _ _ _ _ _ _ _).eqSymm)
  exact congrInst2 _ ((coeff_map_power _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (coeff_power_congr _ _ _ _ img (.eqRefl _))) (.eqRefl _)

#print axioms jet_map_product
#print axioms map_factor_at
#print axioms jet_map_orbit

end LeanProofs.IPRA.Algebra.FiniteSeries
