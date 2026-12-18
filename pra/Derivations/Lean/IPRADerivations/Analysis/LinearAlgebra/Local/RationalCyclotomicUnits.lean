import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGenerator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicTower

/-!
# Independence of the cyclotomic gauge under prime-to-p powers

The row lattices of I−U and I−Uᵃ agree when p does not divide a.
The two operators commute, so their powers define the same filtration.
This gives the same valuation on all integral coefficient matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomicLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (power power_integral commutes flip commute_difference commute_power
  orbit_zero_of_period prime_period)
open RationalLatticeDivisibility (basis power_basis depth subst_depth transfer depth_power power_first
  valid gauge gauge_measured zero_inf le_of_depth)
open RationalLocalModuleLength (subModLattice_trans subModLattice_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (orbit_stride_unit)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U W V X m p h d j : PTm n}

theorem unit_action (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (u : Γ ⊢[PRAAx] neg (dvd p j)) : Γ ⊢[PRAAx] action p (power U m j) m h :=
  action_of_sum hp (power_integral _ _ _ _ hp t.andE₁)
    (orbit_stride_unit hp (orbit_zero_of_period (prime_period h t.andE₂.andE₁) t.andE₂.andE₂)
      u (mul_comm _ _))

theorem unit_shift (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (u : Γ ⊢[PRAAx] neg (dvd p j)) :
    Γ ⊢[PRAAx] shift p (δ U m) m (δ (power U m j) m) one := by
  have a := radius hp (unit_action hp t u)
  refine shift_of_value hp t a.andE₁
    (commute_difference (flip (commute_difference (commute_power _ (matEq_refl _ _ _)))))
    (multiple _ hp t.andE₁ (transfer hp (matEq_symm (power_first _ _)) (depth_power one hp (radius hp t).andE₁))) ?_
  ipra_rw [Common.mul_one_right] using [ZT.subst_eq,ZT.subst_ofNat]
  exact a.andE₂

theorem gauge_le_of_depth_one (a : Γ ⊢[PRAAx] valid p W m d) (b : Γ ⊢[PRAAx] valid p V m d)
    (c : Γ ⊢[PRAAx] commutes V W m) (e : Γ ⊢[PRAAx] depth p W m V one)
    (x : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] valLE (gauge p V m d X) (gauge p W m d X) := by
  have hp := a.andE₁
  have w := a.andE₂.andE₂.andE₁
  have v := b.andE₂.andE₂.andE₁
  have y := gauge_measured a x
  ipra_cases gauge_measured b x as [inf,fin] with [hp,w,v,a,c,e,y]
  · exact valLE_inf_right _ (zero_inf a y inf.andE₂)
  · refine valLE_trans fin.andE₁.andE₁ (le_of_depth a y ?_)
    let k := RationalLatticeDivisibility.order p V m X d
    have f := (power_basis k hp v).andE₁
    refine subModLattice_trans hp f.andE₁ f.andE₂ fin.andE₂.andE₁ ?_
    have y := product_depth k hp w c e
    ipra_rw [one_mul] at y using [subst_depth]
    exact y

theorem unit_gauge (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] action p U m h)
    (u : Γ ⊢[PRAAx] neg (dvd p j)) (x : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] valEq (localValue p (power U m j) m h X) (localValue p U m h X) := by
  have s := unit_shift hp t u
  have a := valid_of_action hp t
  have b := valid_of_action hp (unit_action hp t u)
  refine .andI (gauge_le_of_depth_one a b s.andE₂.andE₁ s.andE₂.andE₂.andE₁ x)
    (gauge_le_of_depth_one b a (flip s.andE₂.andE₁) ?_ x)
  have v := (power_basis one hp s.andE₁).andE₁
  exact subModLattice_congr_matEq hp s.andE₁.andE₁ s.andE₁.andE₂ v.andE₁ v.andE₂
    (power_first _ _) (matEq_symm (power_first _ _)) s.andE₂.andE₂.andE₂

#print axioms unit_action
#print axioms unit_shift
#print axioms gauge_le_of_depth_one
#print axioms unit_gauge

end LeanProofs.IPRA.Analysis.RationalCyclotomicLattice
