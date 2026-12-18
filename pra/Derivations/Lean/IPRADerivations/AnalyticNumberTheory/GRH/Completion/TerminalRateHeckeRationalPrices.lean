import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeScalarPrices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarLiftPrice

/-! # A scalar multiplier in the Hecke comparison

Take one rational hᵢ per lift, independent of the prime. The logarithmic
price uses its finite part, and the signed cost at p is −S vₚ(tᵢ hᵢ).
The identity on a line supplies the lift required by the chain proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalFinitePart (family finiteRow)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftCompression (Lift)
open RationalLogarithmRate (scalarFactors)
open RationalProductValues (regular)
open SignedPrimeHeight (ScalarLevel)
open TerminalCorrectedGram (Data)

structure RationalInputs where
  X : ScalarLevel
  M : PTm 2
  u : PTm 1
  F : CyclicSlots
  H : CyclicSlots

namespace RationalInputs

variable {Γ : List (Fm PTm 1)} (d : RationalInputs) (b : LocalField) (a : Data 1)
  (G V : PTm 2) (q p m N K : PTm 1)

def scalar : ScalarInputs := ⟨d.X,Lift.scalar d.M,d.u,d.F,d.H⟩

def cyclic := d.scalar.cyclic

def prices : PriceInputs :=
  let r := d.X.directRows d.M d.u (a.degree*b.power N)
  let cost := finiteRow (multiply scalarOne d.M) d.u N K
  { d.cyclic.withLiftCost b a N cost with charges := r, rows := r }

def tests := regular d.M m d.u ⋏ d.scalar.levelTests b a G V q p m N

theorem tests_scalar (hv : Γ ⊢[PRAAx] le one a.columnCount)
    (h : Γ ⊢[PRAAx] d.tests b a G V q p m N) :
    Γ ⊢[PRAAx] d.cyclic.tests b a G V q p m N (d.prices b a N K).rows :=
  d.scalar.tests_using b a G V q p m N d.M (Lift.scalar_at _ _ _) hv h.andE₂

theorem regular_scalar {m : PTm 1} (h : Γ ⊢[PRAAx] regular d.M m d.u) :
    Γ ⊢[PRAAx] regular d.cyclic.U.L.factor m d.u :=
  Lift.scalar_regular h

theorem log_scalar (hd : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] scalarFactors (family d.cyclic.U.L.factor) (d.prices b a N K).cost m
      (pairT N d.u) K (var 0) :=
  Lift.scalar_price d.M d.u m N K hd

#print axioms tests_scalar
#print axioms regular_scalar
#print axioms log_scalar

end RationalInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
