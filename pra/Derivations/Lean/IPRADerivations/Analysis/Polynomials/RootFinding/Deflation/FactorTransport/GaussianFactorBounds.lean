import IPRADerivations.Core.BinderTactics
import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.FactorTransport.GaussianFactorParameters
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-!
# Coefficient and root bounds throughout actual deflation

The actual input computes A0 and epsilon. At each active stage its genuine
local RD contract gives a small residual; the proved monic radius theorem
gives the original Euclidean root radius; actual synthetic division then
gives the next coefficient bound A_(j+1). Induction on the bounded universal
coefficient condition is compiled into a quantifier-free bit equation.
There is no supplied global coefficient, radius or residual invariant.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianFactorBounds

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFactorParameters
  (initialA toleranceDenominator polynomial rootAt monicRD)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (coefficientBounds)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stageBound (C N j : PTm n) : PTm n := GaussianFactorBudget.bound N (initialA C) j
ipra_subst stageBound

theorem bounds_congr {C D A B : PTm n} (hC : Γ ⊢[PRAAx] C ≐ D) (hA : Γ ⊢[PRAAx] A ≐ B)
    (h : Γ ⊢[PRAAx] coefficientBounds C A) : Γ ⊢[PRAAx] coefficientBounds D B := by
  simpa using Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (coefficientBounds (var 0) (var 1) : Fm PTm 2)
    ![C,A] ![D,B] (fun i => by fin_cases i; exact hC; exact hA) (by simpa using h)

theorem stage_shape (step : PR 3) (C N p q j : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hm : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hj : Γ ⊢[PRAAx] le j N) : Γ ⊢[PRAAx]
    length (polynomial step C N p q j) ≐ succ (GaussianRationalDeflation.remaining N j) ⋏
      (entry (polynomial step C N p q j) zero ≐ qone) :=
  GaussianRationalDeflation.polynomial_invariant _ _ _ _ _ _ hC hm hj

theorem stage_radius_from_coefficients (step : PR 3) (C N p q j : PTm n)
    (hRD : Γ ⊢[PRAAx] monicRD step) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hm : Γ ⊢[PRAAx] entry C zero ≐ qone) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] le p q) (hj : Γ ⊢[PRAAx] lt j N)
    (hcoeff : Γ ⊢[PRAAx] coefficientBounds (polynomial step C N p q j) (stageBound C N j)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (rootAt step C N p q j) (stageBound C N j+two) one :=
  let shape := stage_shape (Γ := Γ) step C N p q j hC hm (le_trans (le_succ_self _) hj)
  GaussianMonicResidualRadius.residual_radius _ _ _ _ (GaussianRationalDeflation.remaining_positive N j hj)
    (GaussianFactorBudget.bound_positive N (initialA C) j (GaussianFactorParameters.initial_positive C))
    shape.andE₁ shape.andE₂ hcoeff
    (GaussianFactorParameters.stage_small_residual step C N p q j hRD hC hm hN hp hpq hj)

theorem coefficient_step (step : PR 3) (C N p q j : PTm n)
    (hRD : Γ ⊢[PRAAx] monicRD step) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hm : Γ ⊢[PRAAx] entry C zero ≐ qone) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] le p q) (hj : Γ ⊢[PRAAx] lt j N)
    (hcoeff : Γ ⊢[PRAAx] coefficientBounds (polynomial step C N p q j) (stageBound C N j)) :
    Γ ⊢[PRAAx] coefficientBounds (polynomial step C N p q (succ j)) (stageBound C N (succ j)) :=
  let small := le_trans (le_succ_self _) hj
  let shape := stage_shape (Γ := Γ) step C N p q j hC hm small
  bounds_congr (GaussianRationalDeflation.polynomial_succ step C N p (toleranceDenominator C N q) j).eqSymm (.eqRefl _)
    (GaussianRationalSyntheticBounds.stage_coefficient_bounds
      (polynomial step C N p q j) (rootAt step C N p q j) (GaussianRationalDeflation.remaining N j)
      N (initialA C) j shape.andE₁ shape.andE₂ hcoeff
      (stage_radius_from_coefficients step C N p q j hRD hC hm hN hp hpq hj hcoeff)
      (le_of_eq_add ((eq_add_of_le small).eqTrans (add_comm _ _))))

def invariant (step : PR 3) (C N p q j : PTm n) : Fm PTm n :=
  le j N ⟶ coefficientBounds (polynomial step C N p q j) (stageBound C N j)

ipra_subst invariant

ipra_bounded coefficientBounds (C A) as coefficientSyntax coefficient_formula

def invariantSyntax (step : PR 3) (C N p q j : PTm n) : BFm n :=
  .imp (.le j N) (coefficientSyntax (polynomial step C N p q j) (stageBound C N j))
theorem invariant_formula (step : PR 3) (C N p q j : PTm n) :
    formula (invariantSyntax step C N p q j) = invariant step C N p q j := by
  simp only [invariantSyntax,formula,BFm.le,coefficient_formula,invariant,le]

theorem coefficient_zero (step : PR 3) (C N p q : PTm n) : Γ ⊢[PRAAx]
    coefficientBounds (polynomial step C N p q zero) (stageBound C N zero) :=
  bounds_congr (GaussianRationalDeflation.polynomial_zero step C N p (toleranceDenominator C N q)).eqSymm
    (GaussianFactorBudget.bound_zero N (initialA C)).eqSymm (GaussianFactorParameters.initial_coefficients C)

/-- Only the QF compiled bit is inducted upon. Reflection returns the
original bounded universal coefficient condition at every numerical stage. -/
theorem all_coefficients (step : PR 3) (C N p q j : PTm n)
    (hRD : Γ ⊢[PRAAx] monicRD step) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hm : Γ ⊢[PRAAx] entry C zero ≐ qone) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] le p q) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] coefficientBounds (polynomial step C N p q j) (stageBound C N j) := by
  have rule : Γ ⊢[PRAAx] invariant step C N p q j := by
    ipra_binduct j using [invariant_formula, subst_invariant]
    · exact .impI (coefficient_zero step C N p q)
    · refine .impI ?_
      ipra_step [ih, bound] with [hRD, hC, hm, hN, hp, hpq] using [one]
      exact coefficient_step _ _ _ _ _ _ hRD hC hm hN hp hpq bound
        (.impE ih (le_trans (le_succ_self _) bound))
  exact .impE rule hj

theorem all_root_radii (step : PR 3) (C N p q j : PTm n)
    (hRD : Γ ⊢[PRAAx] monicRD step) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hm : Γ ⊢[PRAAx] entry C zero ≐ qone) (hN : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hpq : Γ ⊢[PRAAx] le p q) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (rootAt step C N p q j) (stageBound C N j+two) one :=
  stage_radius_from_coefficients _ _ _ _ _ _ hRD hC hm hN hp hpq hj
    (all_coefficients _ _ _ _ _ _ hRD hC hm hN hp hpq (le_trans (le_succ_self _) hj))

theorem actual_deflation_bounds_closed (step : PR 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (monicRD step ⟶ length (var 0) ≐ succ (var 1) ⟶ entry (var 0) zero ≐ qone ⟶
      le one (var 1) ⟶ le one (var 2) ⟶ le (var 2) (var 3) ⟶ le (var 4) (var 1) ⟶
        coefficientBounds (polynomial step (var 0) (var 1) (var 2) (var 3) (var 4))
          (stageBound (var 0) (var 1) (var 4))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI (.impI (all_coefficients _ _ _ _ _ _
    Prf.hyp0.wk.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0))))))))

theorem actual_deflation_radii_closed (step : PR 3) : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (monicRD step ⟶ length (var 0) ≐ succ (var 1) ⟶ entry (var 0) zero ≐ qone ⟶
      le one (var 1) ⟶ le one (var 2) ⟶ le (var 2) (var 3) ⟶ lt (var 4) (var 1) ⟶
        GaussianRationalMetric.bounded (rootAt step (var 0) (var 1) (var 2) (var 3) (var 4))
          (stageBound (var 0) (var 1) (var 4)+two) one) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI (.impI (all_root_radii _ _ _ _ _ _
    Prf.hyp0.wk.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk.wk Prf.hyp0.wk.wk.wk.wk
    Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp1 Prf.hyp0))))))))

end LeanProofs.IPRA.Analysis.GaussianFactorBounds
