import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.FiniteAlgebra.ResidueKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaShiftBasis

/-! Construct a quotient by X^I of a difference that vanishes after projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (kernelQuotient subst_kernelQuotient kernelTail
  subst_kernelTail kernel_tail_reduced kernel_tail_zero kernel_decomposition)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first summand absorbs p. The second shifts only the residual
terms, all of whose first I coordinates are zero. -/
def parameterQuotient (Q p D I R S V A B : PTm n) :=
  sumVector Q D
    (kernelScale Q D R S I (MonicBasis.basis Q D one) V (kernelQuotient Q p D A B))
    (shiftVector Q D I (kernelTail Q p D A B))
ipra_subst parameterQuotient [subst_sumVector,subst_kernelScale,MonicBasis.subst_basis,
  subst_kernelQuotient,subst_shiftVector,subst_kernelTail]

theorem kernel_lift (Q p D I R S U V A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le two Q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hD : Γ ⊢[PRAAx] le two D) (hi : Γ ⊢[PRAAx] le I D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (inv : Γ ⊢[PRAAx] monicMul Q D R S U V ≐ unit (monicPacket Q D R S))
    (same : Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B) :
    let X := generatorPower Q D R S I
    let E := parameterQuotient Q p D I R S V A B
    Γ ⊢[PRAAx] scalarVector Q D one A ≐ sumVector Q D B (monicMul Q D R S X E) := by
  intro X E
  have pos := le_trans Common.one_le_two hQ
  have dim := le_trans Common.one_le_two hD
  have shifted : Γ ⊢[PRAAx] monicMul Q D R S X (shiftVector Q D I (kernelTail Q p D A B)) ≐
      kernelTail Q p D A B := by
    refine Prf.eqTrans ?_ (kernel_tail_reduced _ _ _ _ _ pos hp hd)
    refine shift_vector _ _ _ _ _ _ hQ hD hR ?_
    ipra_enter [hl] with [pos,hp,hd,hi,same] using [subst_scalarVector,subst_kernelTail,dvd]
    exact kernel_tail_zero _ _ _ _ _ _ _ pos hp hd hi same hl
  have scaled := kernel_scale Q D R S p I (MonicBasis.basis Q D one) U V
    (kernelQuotient Q p D A B) hQ dim hR hi root inv
  refine (kernel_decomposition Q p D A B pos hp).eqTrans ((add_assoc_vec _ _ _ _ _ pos).eqTrans ?_)
  exact sum_congr _ _ (.eqRefl _) ((sum_congr _ _ scaled shifted.eqSymm).eqTrans
    (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm)

#print axioms kernel_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
