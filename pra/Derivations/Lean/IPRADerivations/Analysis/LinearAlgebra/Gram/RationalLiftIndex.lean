import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaleDisc

/-! # Exact index formula for an integral lift

The volume of the stack is a minor times the volume of a chart.
Use the ambient determinant to remove the latter. This leaves an
identity of natural numbers with all denominators explicit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E S U C H δ T : PTm n}

def indexEquation (J D E δ : PTm n) :=
  pw (magnitude J) two * magnitude D * denominatorOf E ≐
    pw δ two * magnitude E * (pw (denominatorOf J) two * denominatorOf D)

def indexCondition (J E T : PTm n) :=
  le (pw T two * magnitude E * pw (denominatorOf J) two)
    (pw (magnitude J) two * denominatorOf E)

theorem lift_index
    (gram : Γ ⊢[PRAAx] rationalEq D (multiply (multiply U U) H))
    (lift : Γ ⊢[PRAAx] rationalEq (scalarAbs S) (multiply (scalarAbs J) (scalarAbs U)))
    (chart : Γ ⊢[PRAAx] rationalEq (scalarAbs S) (multiply (natCode δ) (scalarAbs C)))
    (ambient : Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (scalarAbs C) (scalarAbs C)) (scalarAbs H)) (scalarAbs E)) :
    Γ ⊢[PRAAx] indexEquation J D E δ :=
  cleared_volume (rationalEq_trans (lift_product gram lift chart)
    (rationalEq_multiply_congr (rationalEq_refl _) ambient))

#print axioms lift_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph
