import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PoweredUnitRatios
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPower
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTail

/-! # The signed height of a square of local ratios

The input families and the local unit may vary with the prime.
The compensating factors are fixed for all primes, allowing one
product formula after squaring the total compensation.
-/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral_product)
open RationalDivision (divide)
open RationalLogarithmRate (under scalarFactors under_scalar_power under_scalar_product)
open RationalPrimeValuation (nonzero value integralFactors nonnegativeTail
  value_nonnegative_of_integral integral_power)
open RationalProductValues (regular charges charge_unit_power subst_regular)
open RationalScalarDeterminantGaussianEmbedding (subst_product)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSupMetric (numeratorOf denominatorOf)

structure SquareRatios where
  X : PTm 2
  Y : PTm 2
  h : PTm 2
  x : PTm 2
  y : PTm 2
  u : PTm 1
  unit : PTm 2
  scalar : PTm 2

def squareRow (A : Family) (n : PTm 1) := combine (A.feeSum n) (A.feeSum n) one

namespace SquareRatios

variable {Γ : List (Fm PTm 1)} {A : Family} {n N K S : PTm 1} {a : ZB}

def multiplier (d : SquareRatios) (n : PTm 1) := power (scalarProduct d.h n d.u) two

def tests (d : SquareRatios) (A : Family) (a : ZB) (n S N : PTm 1) :=
  let p := var 0
  let k := Syn.shift n
  let s := Syn.shift S
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    regular d.X k d.x ⋏ regular d.Y k d.y ⋏ nonzero d.unit ⋏
    ZT.eq (value p d.unit) (ZT.ofNat zero) ⋏
    rationalEq d.scalar (multiply d.unit (power (divide (scalarProduct d.X k d.x) (scalarProduct d.Y k d.y)) two)) ⋏
    zle (a.val p (var 1)) (-(ZT.ofNat s*value p d.scalar)) ⋏
    charges d.X d.Y d.h (weighted A.finite A.weight) p k s d.x d.y (Syn.shift d.u)
      (pairT p (var 1)))

variable (d : SquareRatios)

theorem under_multiplier (hd : Γ ⊢[PRAAx] le one K)
    (cost : Γ ⊢[PRAAx] scalarFactors d.h A.arch n d.u K (var 0)) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (d.multiplier n))) (denominatorOf (d.multiplier n))
      K (ZT.ofNat two*A.archSum n) :=
  under_scalar_power two hd (under_scalar_product hd cost)

theorem tail (hf : Γ ⊢[PRAAx] integralFactors d.h n d.u N) :
    Γ ⊢[PRAAx] nonnegativeTail (d.multiplier n) N := by
  unfold nonnegativeTail multiplier
  ipra_enter [hp,hn] using [subst_power,subst_product]
  exact value_nonnegative_of_integral hp (integral_power _ hp
    (integral_product _ _ _ _ hp ((hf.allOpen.wk.wk.impE hp).impE hn)))

theorem local_bounds (hh : Γ ⊢[PRAAx] regular d.h n d.u)
    (h : Γ ⊢[PRAAx] d.tests A a n S N) :
    Γ ⊢[PRAAx] localBounds a (squareRow A n) (d.multiplier n) S N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp] with [hh] using [subst_regular]
  ipra_scope p sh Δ
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,hq,unit,eq,read,cost⟩
  have cap := charge_unit_power two hp hx hy hh cost hq unit eq
  have price := combine_at (Δ := Δ) (A.feeSum n) (A.feeSum n) one p (var 1)
  have shn : GRH.SignedGammaWindowSelection.Grid.scalarAt n (var 1 : PTm 2) = Syn.shift n := by
    have e := congrArg Syn.shift (at_variable n)
    simp only [Syn.shift,GRH.SignedGammaWindowSelection.Grid.subst_scalarAt,Syn.subst_var] at e
    exact e
  unfold Family.feeSum at price
  rw [fees_at,shn] at price
  unfold GRH.TerminalEmbeddingMean.total at price
  simp only [squareRow,Family.feeSum,multiplier,subst_power,subst_product,two,one,
    PTm.subst_succ,PTm.subst_zero]
  ipra_zle [GRH.SignedGammaWindowSelection.Grid.scalarAt,PTm.subst_succ,PTm.subst_zero,one,two,Syn.shift,p,Δ]
    zsl read + zsl cap with ZT.toZ_eq price

#print axioms under_multiplier
#print axioms tail
#print axioms local_bounds

end SquareRatios

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
