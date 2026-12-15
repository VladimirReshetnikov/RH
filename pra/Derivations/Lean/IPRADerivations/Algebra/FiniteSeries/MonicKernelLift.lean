import IPRADerivations.Algebra.FiniteSeries.MonicShiftBasis
import IPRADerivations.Algebra.FiniteSeries.MonicFactorization
import IPRADerivations.Algebra.FiniteAlgebra.ResidueKernel

/-! Construct a quotient by X^I of a difference that vanishes after projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (kernelQuotient subst_kernelQuotient kernelTail
  subst_kernelTail kernel_tail_reduced kernel_tail_zero kernel_decomposition)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first summand absorbs p. The second shifts only the residual
terms, all of whose first I coordinates are zero. -/
def parameterQuotient (Q p D I R S V A B : PTm n) :=
  coeffAdd Q D
    (kernelScale Q D R S I (basis Q D one) V (kernelQuotient Q p D A B))
    (shiftVector Q D I (kernelTail Q p D A B))
omit [Coefficients] in
ipra_subst parameterQuotient [subst_coeffAdd,subst_kernelScale,subst_basis,
  subst_kernelQuotient,subst_shiftVector,subst_kernelTail]

theorem kernel_lift [MonicCoefficients] [CoordinateCoefficients] (Q p D I R S U V A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] coeffPower Q D R S (basis Q D one) D ≐ coeffScale Q D p U)
    (inv : Γ ⊢[PRAAx] coeffMul Q D R S U V ≐ coeffUnit Q D R S)
    (same : Γ ⊢[PRAAx] coeffScale p I one A ≐ coeffScale p I one B) :
    let X := coeffPower Q D R S (basis Q D one) I
    let E := parameterQuotient Q p D I R S V A B
    Γ ⊢[PRAAx] coeffScale Q D one A ≐ coeffAdd Q D B (coeffMul Q D R S X E) := by
  intro X E
  have pos := le_trans Common.one_le_two hQ
  have dim := le_trans Common.one_le_two hD
  have shifted : Γ ⊢[PRAAx] coeffMul Q D R S X (shiftVector Q D I (kernelTail Q p D A B)) ≐
      kernelTail Q p D A B := by
    have reduced : Γ ⊢[PRAAx] coeffScale Q D one (kernelTail Q p D A B) ≐ kernelTail Q p D A B := by
      rw [coordinate_scale]
      exact kernel_tail_reduced Q p D A B pos hp hd
    refine Prf.eqTrans ?_ reduced
    refine shift_vector _ _ _ _ _ _ hQ hD hR ?_
    ipra_enter [hl] with [pos,hp,hd,hi,same] using [subst_coeffScale,subst_kernelTail,dvd]
    rw [coordinate_scale, coordinate_scale] at same
    exact kernel_tail_zero _ _ _ _ _ _ _ pos hp hd hi same hl
  have scaled := kernel_scale Q D R S p I (basis Q D one) U V
    (kernelQuotient Q p D A B) hQ dim hR hi root inv
  have decomp : Γ ⊢[PRAAx] coeffScale Q D one A ≐
      coeffAdd Q D (coeffAdd Q D B (coeffScale Q D p (kernelQuotient Q p D A B)))
        (kernelTail Q p D A B) := by
    simp only [coordinate_scale, coordinate_add]
    exact kernel_decomposition Q p D A B pos hp
  refine decomp.eqTrans ((add_assoc_vec _ _ _ _ _ pos).eqTrans ?_)
  exact sum_congr _ _ (.eqRefl _) ((sum_congr _ _ scaled shifted.eqSymm).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm)

#print axioms kernel_lift

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
