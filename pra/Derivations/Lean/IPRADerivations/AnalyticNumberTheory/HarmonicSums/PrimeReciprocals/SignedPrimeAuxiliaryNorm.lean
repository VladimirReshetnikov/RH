import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NormPowerRatios
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeChainRatios
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSquareRatios

/-! # Auxiliary scalar fees from proportional squared norms

Use the ratio of the two squared norms directly. The common constant
cancels and the signed power of a conductor contributes zero at the
chosen prime. The remaining square has the same compensating factors
as the unsquared chain comparison.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide multiply_one_left rationalEq_of_eq rationalEq_recode
  rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (nonzero signedPower value value_power)
open RationalPrimeValuationOrder (value_one value_divide)
open RationalProductValues (regular value_product scaled_norm_ratio)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power)

variable {Γ : List (Fm PTm 1)} {A : Family} {R : ZB} {a b C Q : PTm 2}
  {l : ZT 2} {n S N : PTm 1} (d : ChainRatios)

def auxiliary (n : PTm 1) : SquareRatios :=
  let k := Syn.shift n
  ⟨d.f, d.g, d.h, d.x, d.y, d.u, scalarOne,
    power (divide (scalarProduct d.f k d.x) (scalarProduct d.g k d.y)) two⟩

def auxiliaryNorms (A : Family) (R : ZB) (a b C Q : PTm 2) (l : ZT 2) (n S N : PTm 1) :=
  let p : PTm 2 := var 0
  let k := Syn.shift n
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    nonzero C ⋏ le one Q ⋏ neg (dvd p Q) ⋏ regular d.f k d.x ⋏ regular d.g k d.y ⋏
    rationalEq a (multiply C (power (scalarProduct d.f k d.x) two)) ⋏
    rationalEq b (multiply (multiply C (signedPower (natCode Q) l))
      (power (scalarProduct d.g k d.y) two)) ⋏
    zle (R.val p (var 1)) (-(ZT.ofNat (Syn.shift S)*value p (divide a b))) ⋏
    d.costs A n S)

theorem tests_of_norms (h : Γ ⊢[PRAAx] d.auxiliaryNorms A R a b C Q l n S N) :
    Γ ⊢[PRAAx] (d.auxiliary n).tests A R n S N := by
  dsimp only [SquareRatios.tests,auxiliary]
  ipra_enter [hi,hp]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hc,hq,nd,hf,hg,e,e',read,cost⟩
  have unit := value_one _ hp
  refine .andI hf (.andI hg (.andI unit.andE₁ (.andI unit.andE₂
    (.andI ?_ (.andI ?_ cost)))))
  · exact rationalEq_symm
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))
  have hx := (value_product hp hf).andE₁
  have hy := (value_product hp hg).andE₁
  have ratio := scaled_norm_ratio l hp hc hq nd hx hy e e'
  have sq := value_power _ _ two hp (value_divide _ _ _ hp hx hy).andE₁
  ipra_zle [Syn.shift] zsl read with 𝔞 (Syn.shift S)*(ZT.toZ_eq ratio.andE₂ - ZT.toZ_eq sq.andE₂)

#print axioms tests_of_norms

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.ChainRatios
