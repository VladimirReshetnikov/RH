import IPRADerivations.Algebra.FiniteSeries.IsogenyFactor
import IPRADerivations.Algebra.FiniteSeries.GeometricEquation
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse

/-! # The nonlinear coefficient in the isogeny recursion

In degree j the smaller coefficients give p^j H. Inverting the
factor 1−N inside the scaled equation fixes the projection of the
quotient without a loss of precision along the recursion. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (quotientVector)
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (scalarVector subst_scalarVector)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A projection with a complementary pair and an explicit nilpotence bound.
The target relation need not vanish and I may be the full width D. -/
def isogenyReduction (q p D I R S r s P K t : PTm n) :=
  le two q ⋏ le one D ⋏ lt R (pw q D) ⋏ dvd p q ⋏
    le one I ⋏ le I D ⋏ lt r (pw p I) ⋏
    coeffHom projectBody q D R S p I r s (pairT p I) ⋏
    scalarVector p I one P ≐ coeffZero p I ⋏
    coeffMul q D R S K P ≐ coeffScale q D p (coeffUnit q D R S) ⋏
    coeffPower q D R S P t ≐ coeffZero q D
omit [Coefficients] in
ipra_subst isogenyReduction [pw,subst_coeffHom,subst_scalarVector,subst_coeffZero,
  subst_coeffMul,subst_coeffScale,subst_coeffUnit,subst_coeffPower]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem isogeny_coefficient (p k D I R S r s P K t j N A H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ j) k)
    (red : Γ ⊢[PRAAx] isogenyReduction (pw p k) p D I R S r s P K t)
    (nil : Γ ⊢[PRAAx] coeffPower (pw p k) D R S N t ≐ coeffZero (pw p k) D)
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ coeffZero p I)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) D one A ≐ A)
    (eq : let q := pw p k
      let mul := coeffMul q D R S
      Γ ⊢[PRAAx] mul P A ≐ coeffAdd q D (mul P (coeffScale q D (pw p j) H)) (mul N (mul P A))) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p j) A ⋏
      scalarVector p I one (quotientVector (pw p j) D A) ≐ scalarVector p I one H := by
  let q := pw p k
  let G := geometric q D R S N t
  let B := coeffMul q D R S P A
  unfold isogenyReduction at red
  ipra_rcases red as ⟨hq,hD,hR,_,lo,hi,hr,hom,_,factor,_⟩
  have pos := le_trans Common.one_le_two hq
  have inv := geometric_inverse q D R S N _ pos hD nil
  have sol := geometric_equation_scaled q D R S G N B (pw p j) P H hq hD hR inv
    (eq.eqTrans (sum_congr _ _ (coeff_scalar_right _ _ _ _ _ _ _ pos hD) (.eqRefl _)))
  have unit := (MonicCoefficients.monic_unit_action q D R S B hq hD hR).eqTrans (one_product _ _ _ _ _ _ pos)
  have clear := isogeny_extract q p D R S P K A (coeffMul q D R S G H) j hq hD hR factor
    (sol.eqTrans unit).eqSymm
  rw [coordinate_scale,coordinate_scale] at clear
  rw [coordinate_scale] at norm
  have value := parameter_quotient p k j D I A _ hp hj hi norm clear
  exact .andI value.andE₁ (value.andE₂.eqTrans
    (project_geometric_action _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ lo hr hom z inv))

theorem isogeny_high (p k D I R S r s P K t j A H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt (succ (succ j)) k)
    (high : Γ ⊢[PRAAx] le one j)
    (red : Γ ⊢[PRAAx] isogenyReduction (pw p k) p D I R S r s P K t)
    (norm : Γ ⊢[PRAAx] coeffScale (pw p k) D one A ≐ A)
    (eq : let q := pw p k
      let mul := coeffMul q D R S
      Γ ⊢[PRAAx] mul P A ≐ coeffAdd q D (mul P (coeffScale q D (pw p (succ j)) H))
        (mul (coeffPower q D R S P (succ j)) A)) :
    Γ ⊢[PRAAx] vectorMultiple D (pw p (succ j)) A ⋏
      scalarVector p I one (quotientVector (pw p (succ j)) D A) ≐ scalarVector p I one H := by
  refine isogeny_coefficient p k D I R S r s P K t (succ j) (coeffPower (pw p k) D R S P j) A H
    hp hj red ?_ ?_ norm ?_
  · unfold isogenyReduction at red
    ipra_rcases red as ⟨hq,hD,hR,_,_,_,_,_,_,_,nil⟩
    exact power_nilpotent_of_nilpotent _ _ _ _ _ _ _ hq hD hR high nil
  · unfold isogenyReduction at red
    ipra_rcases red as ⟨_,_,_,_,_,_,_,hom,z,_,_⟩
    exact project_isogeny_power _ _ _ _ _ _ _ _ _ _ hom z high
  · refine eq.eqTrans (sum_congr _ _ (.eqRefl _) ?_)
    exact (mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ red.andE₁ red.andE₂.andE₁ red.andE₂.andE₂.andE₁)

#print axioms subst_isogenyReduction
#print axioms isogeny_coefficient
#print axioms isogeny_high

end LeanProofs.IPRA.Algebra.FiniteSeries
