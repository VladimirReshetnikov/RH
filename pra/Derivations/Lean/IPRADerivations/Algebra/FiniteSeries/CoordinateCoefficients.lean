import IPRADerivations.Algebra.FiniteSeries.Coefficients
import IPRADerivations.Algebra.FiniteAlgebra.ResidueSums
import IPRADerivations.Algebra.FiniteAlgebra.ResidueVectorSumFold

/-! # Coefficient algebras with packed residue coordinates

Fix the representation of zero, scaling, addition and finite sums.
No multiplication tensor or rational lift is required. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sumVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueVectorSumFold (residueVectorSumFold)

class CoordinateCoefficients [Coefficients] where
  coordinate_zero {n : ℕ} (q m : PTm n) : coeffZero q m = digitRows q m zero
  coordinate_scale {n : ℕ} (q m a A : PTm n) : coeffScale q m a A = scalarVector q m a A
  coordinate_add {n : ℕ} (q m A B : PTm n) : coeffAdd q m A B = sumVector q m A B
  coordinate_sum {n : ℕ} (f : PTm 2) (q m N x : PTm n) :
    coeffSum f q m N x = residueVectorSumFold f q m N x

end LeanProofs.IPRA.Algebra.FiniteSeries
