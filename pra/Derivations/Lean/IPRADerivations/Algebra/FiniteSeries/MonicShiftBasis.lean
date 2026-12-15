import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.Folds
import IPRADerivations.Algebra.FiniteAlgebra.ResidueScalarLaws

/-! Divide a vector supported from I onwards by the I-th power of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody scalar_vector_dvd)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_basis [MonicCoefficients] (q D R S I i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hi : Γ ⊢[PRAAx] lt i D) (live : Γ ⊢[PRAAx] le I i) :
    let basisAt := basis q D
    Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S (basis q D one) I) (basisAt (monus i I)) ≐ basisAt i := by
  intro basisAt
  have d := le_trans Common.one_le_two hD
  have low := lt_of_le_of_lt (Common.monus_le_self i I) hi
  have e := generator_power q D R S (monus i I) hq hD hR low
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) e.eqSymm).eqTrans ?_
  refine (coeff_power_add _ _ _ _ _ _ _ hq d hR).eqSymm.eqTrans ?_
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le live).eqSymm).eqTrans
    (generator_power _ _ _ _ _ hq hD hR hi)

def shiftBody : PTm 2 :=
  let q := fstT (var 1)
  let D := sndT (var 1)
  let i := var 0
  coeffScale q (fstT D) (entry (sndT (sndT D)) i)
    (basis q (fstT D) (monus i (fstT (sndT D))))

theorem shift_at (q D I A i : PTm n) :
    Γ ⊢[PRAAx] inst2 shiftBody i (pairT q (pairT D (pairT I A))) ≐
      coeffScale q D (entry A i) (basis q D (monus i I)) := by
  ipra_eval [shiftBody,subst_coeffScale,subst_entry,subst_basis]

theorem shift_row [MonicCoefficients] [CoordinateCoefficients] (q D R S I A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hi : Γ ⊢[PRAAx] lt i D) (low : Γ ⊢[PRAAx] lt i I ⟶ entry A i ≐ zero) :
    Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S (basis q D one) I)
      (inst2 shiftBody i (pairT q (pairT D (pairT I A)))) ≐
      inst2 basisSumBody i (pairT q (pairT D A)) := by
  have pos := le_trans Common.one_le_two hq
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (shift_at _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (coordinate_basis_at _ _ _ _).eqSymm)
  refine (coeff_scalar_right _ _ _ _ _ _ _ pos (le_trans Common.one_le_two hD)).eqTrans ?_
  ipra_cases (lt_or_le i I) as [small,live] with [hq,hD,hR,hi,low,pos]
  · have z : _ ⊢[PRAAx] dvd q (entry A i) :=
      (congrAp2 remF (low.impE small) (.eqRefl _)).eqTrans (rem_zero _)
    rw [coordinate_scale, coordinate_scale]
    exact (scalar_vector_dvd _ _ _ _ pos z).eqTrans (scalar_vector_dvd _ _ _ _ pos z).eqSymm
  · exact scalar_right_congr _ _ _ (shifted_basis _ _ _ _ _ _ hq hD hR hi live)

def shiftVector (q D I A : PTm n) :=
  coeffSum shiftBody q D D (pairT q (pairT D (pairT I A)))
omit [Coefficients] in
ipra_subst shiftVector [subst_coeffSum]

theorem shift_vector [MonicCoefficients] [CoordinateCoefficients] (q D R S I A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift I) ⟶ entry (Syn.shift A) (var 0) ≐ zero)) :
    Γ ⊢[PRAAx] coeffMul q D R S (coeffPower q D R S (basis q D one) I) (shiftVector q D I A) ≐
      coeffScale q D one A := by
  refine Prf.eqTrans ?_ (coordinate_basis_sum q D A hq)
  refine fold_product shiftBody basisSumBody q D R S _ D _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hD,hR] using [subst_coeffPower,subst_basis,subst_inst2]
  exact shift_row _ _ _ _ _ _ _ hq hD hR hi low.allOpen.wk

#print axioms shifted_basis
#print axioms shift_at
#print axioms shift_row
#print axioms shift_vector

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
