import IPRADerivations.Algebra.FiniteAlgebra.ResidueDivision
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.LinearReduction
import IPRADerivations.Algebra.FiniteSeries.ReducedOutput

/-! # Linear maps into normalized residue coordinates

Split an input into quotient and remainder at the output modulus.
Scaling kills the quotient, so the map factors through the remainder.
If the output modulus divides the input modulus, the same program
remains linear on the smaller residue algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')

variable [Coefficients] [CoordinateCoefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_residue (f : PTm 2) (q F p I x A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] inst2 f (coeffScale p F one A) x ≐ inst2 f A x := by
  have div : Γ ⊢[PRAAx] coeffScale q F one A ≐
      coeffAdd q F (coeffScale q F p (quotientVector p F A)) (coeffScale p F one A) := by
    simp only [coordinate_add,coordinate_scale]
    exact vector_division _ _ _ _ hq hp
  have vanish := (linear_reduction_scale f q F p I x p (quotientVector p F A) lin).eqTrans
    (ModularCoefficients.coeff_scale_dvd _ _ _ _ hp (dvd_self' (Common.pos_of_one_le hp)))
  refine Prf.eqSymm ?_
  refine (reduced_output_at _ _ _ _ A red).eqSymm.eqTrans ?_
  refine (linear_reduction_scale f q F p I x one A lin).eqSymm.eqTrans ?_
  refine (congrInst2 f div (.eqRefl _)).eqTrans ?_
  refine (linear_reduction_add f _ _ _ _ _ _ _ lin).eqTrans ?_
  refine (sum_congr _ _ vanish (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (reduced_output_at _ _ _ _ _ red))
  simp only [coordinate_add,coordinate_zero,coordinate_scale]
  exact (one_vec _ _ _).eqSymm

theorem linear_residue_congr (f : PTm 2) (q F p I x A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x)
    (eq : Γ ⊢[PRAAx] coeffScale p F one A ≐ coeffScale p F one B) :
    Γ ⊢[PRAAx] inst2 f A x ≐ inst2 f B x :=
  (linear_residue _ _ _ _ _ _ _ hq hp lin red).eqSymm.eqTrans
    ((congrInst2 f eq (.eqRefl _)).eqTrans (linear_residue _ _ _ _ _ _ _ hq hp lin red))

theorem residue_linearity (f : PTm 2) (q F p I x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p q)
    (lin : Γ ⊢[PRAAx] linearReduction f q F p I x) (red : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] linearReduction f p F p I x := by
  have self := dvd_self' (Common.pos_of_one_le hp)
  refine .andI (.andI ?_ ?_) ?_
  · refine Prf.eqTrans ?_ lin.andE₁.andE₁
    refine linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red ?_
    simp only [coordinate_scale,coordinate_zero]
    exact ((project_zero p p F F (le_refl _)).eqTrans (project_zero p q F F (le_refl _)).eqSymm)
  · ipra_enter with [hp,hq,hd,self,lin,red] using [subst_homAdd,subst_linearReduction,
      subst_reducedOutput,dvd]
    unfold homAdd
    refine Prf.eqTrans ?_ (linear_reduction_add f _ _ _ _ _ _ _ lin)
    refine linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red ?_
    simp only [coordinate_scale,coordinate_add]
    exact ((project_sum _ _ _ _ _ _ hp hp self (le_refl _)).eqTrans
        (project_sum _ _ _ _ _ _ hp hq hd (le_refl _)).eqSymm)
  · unfold homNatScale homScale
    ipra_enter with [hp,hq,hd,self,lin,red] using [subst_inst2,subst_coeffScale,subst_linearReduction,
      subst_reducedOutput,dvd]
    refine Prf.eqTrans ?_ (linear_reduction_scale f _ _ _ _ _ _ _ lin)
    refine linear_residue_congr f _ _ _ _ _ _ _ hq hp lin red ?_
    simp only [coordinate_scale]
    exact ((project_scale _ _ _ _ _ _ hp hp self (le_refl _)).eqTrans
        (project_scale _ _ _ _ _ _ hp hq hd (le_refl _)).eqSymm)

#print axioms linear_residue
#print axioms linear_residue_congr
#print axioms residue_linearity

end LeanProofs.IPRA.Algebra.FiniteSeries
