import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainBlockPrice
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDiagram
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFactors

/-! # Individual factors of the scalar correction

The coefficient blocks of the two triangles can vary with the prime.
Use the same list of compensating factors at infinity and at all
finite places. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_shift)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalChainVolume (entries price_of_entries)
open RationalDeterminantPrimeIntegral (integral_product)
open RationalDivision (divide)
open RationalLogarithmRate (under scalarFactors under_scalar_product)
open RationalPrimeValuation (value integralTail integralFactors)
open RationalProductValues (regular charges)
open RationalScalarDeterminantGaussianEmbedding (subst_product)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalSupMetric (numeratorOf denominatorOf)

structure ChainRatios where
  f : PTm 2
  g : PTm 2
  h : PTm 2
  x : PTm 2
  y : PTm 2
  u : PTm 1

namespace ChainRatios

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {X Y : Fiber} {A : Family} {m b S K N k v : PTm 1} (d : ChainRatios)

def base (k : PTm 1) := scalarProduct d.h k d.u

theorem real (hd : Γ ⊢[PRAAx] le one K)
    (cost : Γ ⊢[PRAAx] scalarFactors d.h A.arch k d.u K (var 0)) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf (d.base k))) (denominatorOf (d.base k)) K (A.archSum k) :=
  under_scalar_product hd cost

theorem tail (hf : Γ ⊢[PRAAx] integralFactors d.h k d.u N) :
    Γ ⊢[PRAAx] integralTail (d.base k) N := by
  unfold integralTail base
  ipra_enter [hp,hn] using [subst_product]
  exact integral_product _ _ _ _ hp ((hf.allOpen.wk.wk.impE hp).impE hn)

def costs (A : Family) (k S : PTm 1) :=
  charges d.f d.g d.h (weighted A.finite A.weight) (var 0) (Syn.shift k) (Syn.shift S)
    d.x d.y (Syn.shift d.u) (pairT (var 0) (var 1))

def blocks (X Y : Fiber) (A : Family) (m b S : PTm 1) :=
  let n := Syn.shift m
  let r := Syn.shift b
  zle (value (var 0) X.q) (value (var 0) Y.q) ⋏
    entries X.diagram.C d.f n r X.key d.x ⋏ entries Y.diagram.C d.g n r Y.key d.y ⋏
    d.costs A (m*m*b) S

def price (X Y : Fiber) (A : Family) (m k S : PTm 1) :=
  let p : PTm 2 := var 0
  zle (-(ZT.ofNat (Syn.shift S)*value p
    (multiply (divide (X.chain m).c (Y.chain m).c) (Syn.shift (d.base k)))))
      ((A.feeSum k).val p (var 1))

theorem price_of_blocks (hp : Δ ⊢[PRAAx] prime (var 0))
    (left : Δ ⊢[PRAAx] X.tests v m) (right : Δ ⊢[PRAAx] Y.tests v m)
    (hh : Δ ⊢[PRAAx] regular d.h (Syn.shift (m*m*b)) (Syn.shift d.u))
    (h : Δ ⊢[PRAAx] d.blocks X Y A m b S) :
    Δ ⊢[PRAAx] d.price X Y A m (m*m*b) S := by
  unfold Fiber.tests RationalChainVolume.Diagram.tests at left right
  ipra_rcases left as ⟨_,_,_,_,_,_,_,_,hc,hq⟩
  ipra_rcases right as ⟨_,_,_,_,_,_,_,_,hc',hq'⟩
  dsimp only [blocks,costs] at h
  ipra_rcases h as ⟨order,first,second,cost⟩
  unfold price Family.feeSum
  dsimp only
  rw [fees_at,at_shift]
  simp only [base,Syn.shift,subst_product,PTm.subst_mul] at cost hh ⊢
  exact price_of_entries hp hc hc' hq hq' order first second hh cost

#print axioms real
#print axioms tail
#print axioms price_of_blocks

end ChainRatios
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
