import IPRADerivations.Algebra.FiniteSeries.CoefficientBlocks
import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients
import IPRADerivations.Algebra.FiniteSeries.CharacterPoints
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSeries

/-! # Geometric cancellation across equal-length blocks

Suppose block b is the first block multiplied by A^b. The whole
sum is the geometric sum times the first block sum. Periodic
scalar weights on powers of W give this pattern with A = W^w. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def blockTwist (f : PTm 2) (q F R S A w m x : PTm n) :=
  let t (z : PTm n) := Syn.shift (Syn.shift z)
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (t w) ⟶
    inst2 f (t w * var 1 + var 0) (t x) ≐ coeffMul (t q) (t F) (t R) (t S)
      (coeffPower (t q) (t F) (t R) (t S) (t A) (var 1)) (inst2 f (var 0) (t x))))
omit [Coefficients] in
ipra_subst blockTwist [subst_inst2,subst_coeffPower,subst_coeffMul,Syn.subst_shift,Syn.shift_subst]

theorem fold_twisted_blocks (f : PTm 2) (q F R S A w m x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (tw : Γ ⊢[PRAAx] blockTwist f q F R S A w m x) :
    Γ ⊢[PRAAx] coeffSum f q F (w*m) x ≐
      coeffMul q F R S (coeffSum geomBody q F m (geomArgs q F R S A)) (coeffSum f q F w x) := by
  unfold blockTwist at tw
  refine (fold_blocks f geomTailBody q F w m x
    (pairT (geomArgs q F R S A) (coeffSum f q F w x)) hq ?_).eqTrans ?_
  · ipra_enter [hb] with [hq] using [subst_pairT,subst_geomArgs,subst_coeffSum]
    have row := (tw.allOpen.wk.impE hb).allOpen
    simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at row
    refine Prf.eqTrans ?_ (geom_tail_at _ _ _ _ _ _ _).eqSymm
    refine (fold_product f (offB f) _ _ _ _ _ _ _ _ hq ?_).eqSymm
    ipra_enter [hi] using [subst_pairT,subst_coeffPower]
    exact ((inst2_offB_pair f _ _ _).eqTrans (row.wk.impE hi)).eqSymm
  · refine Prf.eqSymm ((coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans
      (fold_product geomBody geomTailBody _ _ _ _ _ _ _ _ hq ?_))
    ipra_enter [_hb] with [hq,hF] using [subst_pairT,subst_geomArgs,subst_coeffSum]
    exact (coeff_mul_comm _ _ _ _ _ _ hq hF).eqTrans
      ((mul_pair_congr _ _ _ _ (geom_at _ _ _ _ _ _) (.eqRefl _)).eqTrans
        (geom_tail_at _ _ _ _ _ _ _).eqSymm)

theorem fold_twisted_blocks_zero (f : PTm 2) (q F R S A w m x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (tw : Γ ⊢[PRAAx] blockTwist f q F R S A w m x)
    (zeroGeom : Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S A) ≐ coeffZero q F) :
    Γ ⊢[PRAAx] coeffSum f q F (w*m) x ≐ coeffZero q F :=
  (fold_twisted_blocks f q F R S A w m x hq hF tw).eqTrans
    ((mul_pair_congr _ _ _ _ zeroGeom (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

def blockPeriodic (c : PTm 2) (w m y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift w)) ⟶
    inst2 c (Syn.shift (Syn.shift w) * var 1 + var 0) (Syn.shift (Syn.shift y)) ≐
      inst2 c (var 0) (Syn.shift (Syn.shift y))))
omit [Coefficients] in
ipra_subst blockPeriodic [subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem scalar_power_body_at (c : PTm 2) (q F R S W y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scalarPowerBody c) i (productData q F R S W y) ≐
      coeffScale q F (inst2 c i y) (coeffPower q F R S W i) := by
  have hi : Γ ⊢[PRAAx] lt i (succ i) := le_refl _
  exact (sequence_decode (scalarPowerBody c) hi).eqSymm.eqTrans
    (scalar_power_at c q F R S W (succ i) y i hi)

theorem periodic_power_twist (c : PTm 2) (q F R S W w m y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (cycles : Γ ⊢[PRAAx] blockPeriodic c w m y) :
    Γ ⊢[PRAAx] blockTwist (scalarPowerBody c) q F R S (coeffPower q F R S W w) w m
      (productData q F R S W y) := by
  unfold blockPeriodic at cycles
  unfold blockTwist
  ipra_enter [hb] with [hq,hF,hR] using [subst_coeffPower,subst_productData,pw]
  have row := (cycles.allOpen.wk.impE hb).allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift,Syn.subst_var] at row
  ipra_enter [hi] with [hq,hF,hR] using [subst_coeffPower,subst_productData,pw]
  ipra_rw [scalar_power_body_at,scalar_power_body_at,row.wk.impE hi,
    coeff_power_add _ _ _ _ _ _ _ hq hF hR,coeff_power_mul _ _ _ _ _ _ _ hq hF hR,
    coeff_scalar_right _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF]
    using [subst_coeffMul,subst_coeffScale,subst_coeffPower]

variable [ModularCoefficients]

theorem geom_sum_zero_of_root (q F R S A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] separatedRoot q F R S A m) :
    Γ ⊢[PRAAx] coeffSum geomBody q F m (geomArgs q F R S A) ≐ coeffZero q F := by
  unfold separatedRoot separatedFromOne at root
  have period := root.andE₁
  have sep := root.andE₂
  ipra_obtain inv := sep with [hq,hF,hR,period] using
    [pw,subst_coeffPower,subst_coeffUnit,subst_coeffSum,subst_geomArgs,subst_coeffZero]
  exact geom_sum_zero _ _ _ _ _ _ _ hq hF hR period inv

theorem fold_periodic_powers_zero (c : PTm 2) (q F R S W w m y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (period : Γ ⊢[PRAAx] coeffPower q F R S W (w*m) ≐ coeffUnit q F R S)
    (sep : Γ ⊢[PRAAx] separatedFromOne q F R S (coeffPower q F R S W w))
    (cycles : Γ ⊢[PRAAx] blockPeriodic c w m y) :
    Γ ⊢[PRAAx] coeffSum (scalarPowerBody c) q F (w*m) (productData q F R S W y) ≐
      coeffZero q F := by
  have per := (coeff_power_mul q F R S W w m hq hF hR).eqSymm.eqTrans period
  exact fold_twisted_blocks_zero _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF
    (periodic_power_twist c q F R S W w m y hq hF hR cycles)
    (geom_sum_zero_of_root _ _ _ _ _ _ hq hF hR (.andI per sep))

#print axioms fold_twisted_blocks
#print axioms fold_twisted_blocks_zero
#print axioms scalar_power_body_at
#print axioms periodic_power_twist
#print axioms geom_sum_zero_of_root
#print axioms fold_periodic_powers_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
