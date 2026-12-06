import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianComputedCharacteristicRootBounds
import IPRADerivations.Analysis.RationalArithmetic.Intervals.RationalIntervalArithmeticPrecision

/-! # Cofinal products of selected roots with a rational cap

An independently observed root can exceed a common rational cap by
one prescribed dyadic allowance. The literal root product has a
degree-powered cap with one uniform allowance at the original clock.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicRootSlackProduct

open_ipra
open GaussianCharacteristicDeterminantProduct (entryF rootProduct rootProductBounds)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianComputedCharacteristicRootBounds (rootsBounded subst_rootsBounded product_of_root_bounds)
open GaussianPolynomialPerturbation (weighted_power)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalSlackRemoval (slack)
open RationalIntervalArithmeticPrecision (natural_power_perturbation perturbation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productSlack (U V K m : PTm n) : PTm n := m*pw (U+K*V) (pred m)*(K*V)

def selectedRootsWithSlack (A m U V K : PTm n) : Fm PTm n := .all
  (rootsBounded (GaussianCharacteristicRootSupport.roots entryF (Syn.shift m) (var 0) (Syn.shift A))
    (Syn.shift m) (Syn.shift U*unit (var 0)+Syn.shift K*Syn.shift V) (Syn.shift V*unit (var 0)))

ipra_subst productSlack
ipra_subst selectedRootsWithSlack [Syn.subst_shift, Syn.shift_subst]

/-- Convert the exact power of a dyadically enlarged scalar radius to a common product slack. -/
theorem product_budget (U V K L m : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (pw (U*L+K*V) m*(pw V m*L)) ((pw U m*L+productSlack U V K m*pw V m)*pw (V*L) m) := by
  let B := K*V
  let M := U+B
  let C := productSlack U V K m
  let N := U*L+B
  let R := M*L
  let Lm := pw L m
  let Vm := pw V m
  have grow : Γ ⊢[PRAAx] le N R :=
    le_congr (by unfold N; ipra_ring) (by unfold R M; ipra_ring)
      (add_le_add_left (U*L) (mul_le_mul_left B hL))
  have sub : Γ ⊢[PRAAx] le (U*L) R := le_trans (le_add_right _ _) grow
  have core : Γ ⊢[PRAAx] le (L*pw N m) (L*pw (U*L) m+GaussianRationalPowerDifference.budget R (L*B) m) :=
    natural_power_perturbation N (U*L) R (L*B) L m grow sub (le_of_eq_add (d := zero) (by unfold N; ipra_ring))
  have error : Γ ⊢[PRAAx] GaussianRationalPowerDifference.budget R (L*B) m ≐ C*Lm := by
    change Γ ⊢[PRAAx] (m*pw R (pred m)*(L*B)) ≐ C*Lm
    exact (congrMul (congrMul (.eqRefl m) (pw_mul_bases M L (pred m))) (.eqRefl _)).eqTrans
      ((show Γ ⊢[PRAAx] m*(pw M (pred m)*pw L (pred m))*(L*B) ≐
        (m*pw L (pred m)*L)*(pw M (pred m)*B) from by ipra_ring).eqTrans
        ((congrMul (weighted_power L m) (.eqRefl _)).eqTrans (by unfold C productSlack M B Lm; ipra_ring)))
  have first := le_congr (.eqRefl _) (congrAdd (.eqRefl _) error) core
  have enlarge : Γ ⊢[PRAAx] le (C*Lm) (C*Lm*Vm) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (C*Lm) (pw_one_le hV m))
  have second := mul_le_mul_right Vm (le_trans first (add_le_add_left (L*pw (U*L) m) enlarge))
  change Γ ⊢[PRAAx] le (pw N m*(Vm*L)) ((pw U m*L+C*Vm)*pw (V*L) m)
  have read : Γ ⊢[PRAAx] (L*pw (U*L) m+C*Lm*Vm)*Vm ≐ (L*(pw U m*Lm)+C*Lm*Vm)*Vm :=
    congrMul (congrAdd (congrMul (.eqRefl L) (pw_mul_bases U L m)) (.eqRefl _)) (.eqRefl _)
  have arrange : Γ ⊢[PRAAx] (L*(pw U m*Lm)+C*Lm*Vm)*Vm ≐ (pw U m*L+C*Vm)*(Vm*Lm) := by
    ipra_ring
  exact le_congr (by ipra_ring) (read.eqTrans (arrange.eqTrans (congrMul (.eqRefl _) (pw_mul_bases V L m).eqSymm))) second

theorem selected_roots_at (A m U V K t : PTm n) (h : Γ ⊢[PRAAx] selectedRootsWithSlack A m U V K) :
    Γ ⊢[PRAAx] rootsBounded (GaussianCharacteristicRootSupport.roots entryF m t A) m (U*unit t+K*V) (V*unit t) := by
  simpa only [selectedRootsWithSlack, subst_rootsBounded, GaussianCharacteristicRootSupport.subst_roots, subst_unit,
    PTm.subst_mul, PTm.subst_add, Syn.inst_zero, Syn.subst_inst_shift, Syn.subst_var] using h.allE t

/-- Pay the root errors after multiplying the selected characteristic
roots, preserving the exact rational cap and the original clock. -/
theorem root_product_slack_at (A m U V K t : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootsBounded (GaussianCharacteristicRootSupport.roots entryF m t A) m
      (U*unit t+K*V) (V*unit t)) :
    Γ ⊢[PRAAx] slack (rootProduct A m t) (pw U m) (pw V m) (productSlack U V K m) t := by
  let L := unit t
  have hL := unit_positive (Γ := Γ) t
  have den := positive_product V L hV hL
  have old := product_of_root_bounds A m t (U*L+K*V) (V*L) den h
  exact bounded_radius_mono _ _ _ _ _ (pw_one_le den m) (positive_product _ _ (pw_one_le hV m) hL)
    (product_budget U V K L m hV hL) old

/-- The cofinal estimate is an input to the exact norm-height comparison. -/
theorem cofinal_root_product_slack (A m U V K : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] selectedRootsWithSlack A m U V K) :
    Γ ⊢[PRAAx] rootProductBounds A m (pw U m) (pw V m) (productSlack U V K m) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let U₁ := Syn.shift U
  let V₁ := Syn.shift V
  let K₁ := Syn.shift K
  have guard : Δ ⊢[PRAAx] selectedRootsWithSlack A₁ m₁ U₁ V₁ K₁ := by
    simpa only [Δ,A₁,m₁,U₁,V₁,K₁,Fm.shift,Syn.shift,subst_selectedRootsWithSlack] using h.shift
  simpa only [Δ,A₁,m₁,U₁,V₁,K₁,Syn.shift,subst_ap2,subst_productSlack] using
    root_product_slack_at A₁ m₁ U₁ V₁ K₁ (var 0) (Order.shift_one_le hV) (selected_roots_at A₁ m₁ U₁ V₁ K₁ (var 0) guard)

end LeanProofs.IPRA.Analysis.GaussianCharacteristicRootSlackProduct
