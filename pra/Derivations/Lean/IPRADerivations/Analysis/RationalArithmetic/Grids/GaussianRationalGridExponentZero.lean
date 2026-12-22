import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalFiniteGridIdentity
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution
import IPRADerivations.Core.LogicTactics

/-! The coefficient at any exponent vanishes if the polynomial vanishes
on its full finite grid. The coefficient buffer is stored in descending
order and exponents beyond the degree return zero by definition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical qzero)
open GaussianRationalFiniteRoots (roots)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside exponent_outside)
open GaussianTranslatedNonconstant (recode_eq recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponent_zero {C N e : PTm n} (len : Γ ⊢[PRAAx] length C ≐ succ N)
    (samples : Γ ⊢[PRAAx] roots C (grid N))
    (can : Γ ⊢[PRAAx] canonical (exponentCoefficient C N e)) :
    Γ ⊢[PRAAx] exponentCoefficient C N e ≐ qzero := by
  ipra_rcases lt_or_le N e as outside | inside with [len,samples,can]
  · exact exponent_outside _ _ _ outside
  · exact (recode_eq _ can).eqSymm.eqTrans ((recode_congr (exponent_inside _ _ _ inside)).eqTrans
      (coefficient_zero _ _ _ len samples (Common.monus_le_self _ _)))

#print axioms exponent_zero

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity
