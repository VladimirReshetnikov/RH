import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NormPowerRatios
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChainRatios

/-! # Price a chain coefficient using proportional squared norms

It suffices to know the two squares up to a common constant and
a signed power of a conductor prime to the current prime. In
particular the factors in the comparison may differ from the
coefficients of the lift squares. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainPrice (at_shift)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalPrimeValuation (nonzero signedPower)
open RationalProductValues (regular charge_norm_ratio)
open RationalScalarDeterminantGaussianEmbedding (subst_product)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power)

variable {Δ : List (Fm PTm 2)} {X Y : Fiber} {A : Family}
  {C Q : PTm 2} {l : ZT 2} {m k S v : PTm 1} (d : ChainRatios)

def norms (X Y : Fiber) (A : Family) (C Q : PTm 2) (l : ZT 2) (m k S : PTm 1) :=
  let p : PTm 2 := var 0
  let n := Syn.shift k
  nonzero C ⋏ le one Q ⋏ neg (dvd p Q) ⋏ regular d.f n d.x ⋏ regular d.g n d.y ⋏
    rationalEq (power (X.chain m).c two) (multiply C (power (scalarProduct d.f n d.x) two)) ⋏
    rationalEq (power (Y.chain m).c two)
      (multiply (multiply C (signedPower (natCode Q) l)) (power (scalarProduct d.g n d.y) two)) ⋏
    d.costs A k S

private theorem nonzero_scalar (h : Δ ⊢[PRAAx] X.tests v m) :
    Δ ⊢[PRAAx] nonzero (X.chain m).c :=
  (X.diagram.factorization h).andE₂.andE₁

theorem price_of_norms (hp : Δ ⊢[PRAAx] prime (var 0))
    (left : Δ ⊢[PRAAx] X.tests v m) (right : Δ ⊢[PRAAx] Y.tests v m)
    (hh : Δ ⊢[PRAAx] regular d.h (Syn.shift k) (Syn.shift d.u))
    (h : Δ ⊢[PRAAx] d.norms X Y A C Q l m k S) :
    Δ ⊢[PRAAx] d.price X Y A m k S := by
  dsimp only [norms,costs] at h
  ipra_rcases h as ⟨hc,hq,away,hf,hg,e,e',cost⟩
  have price := charge_norm_ratio l hp (nonzero_scalar left) (nonzero_scalar right)
    hc hq away hf hg e e' hh cost
  dsimp only [ChainRatios.price,Family.feeSum]
  rw [fees_at,at_shift]
  simp only [base,Syn.shift,subst_product]
  exact price

#print axioms price_of_norms

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios
