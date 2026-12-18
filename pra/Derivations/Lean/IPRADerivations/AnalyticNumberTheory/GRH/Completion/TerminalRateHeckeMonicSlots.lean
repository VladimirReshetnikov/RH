import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyNonzero
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMonicProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCommonPower

/-! # Local slot tests in a monic field

A nonzero element in the field has nonzero norm. To compare the
product with a reference scalar it therefore suffices to test the
coefficients of the single reduced product after multiplication.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_refl)
open RationalIntegralCompanion (rows)
open RationalMonicConstant (constant)
open RationalMonicDomain (domain)
open RationalMonicFamilyProduct (comparison shapes liveFactors regular_of_live nonzero_comparison
  nonzero_constant)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (subst_power)
open SignedPrimeHeight (NormList Evaluation)

structure MonicSlots where
  count : PTm 1
  evaluation : Evaluation
  action : PTm 2
  exponents : PTm 2
  factors : PTm 2
  key : PTm 2

namespace MonicSlots

variable {Δ : List (Fm PTm 2)} (s : MonicSlots) {q p D P : PTm 1} {F m A G : PTm 2}

def over (F m d : PTm 2) : NormSlotData :=
  ⟨s.count,s.evaluation,s.action,s.exponents,NormList.monic s.factors F m s.key d⟩

def tests (F m d A t : PTm 2) (q p D P : PTm 1) :=
  let B := comparison s.factors F A m (Syn.shift s.count) s.key t
  s.evaluation.slots s.action s.exponents ((s.over F m d).norms.readings P) q p s.count (D*P) ⋏
    shapes s.factors m (Syn.shift s.count) s.key ⋏
    liveFactors s.factors m (Syn.shift s.count) s.key ⋏ rows (var 0) B m

theorem check (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one m) (len : Δ ⊢[PRAAx] length F ≐ m)
    (hf : Δ ⊢[PRAAx] rowShape F m zero) (field : Δ ⊢[PRAAx] domain F m)
    (modulus : Δ ⊢[PRAAx] rows (var 0) F m)
    {d h t : PTm 2} (hd : Δ ⊢[PRAAx] le one d) (ht : Δ ⊢[PRAAx] le one t)
    (ha : Δ ⊢[PRAAx] rowShape A m zero) (nz : Δ ⊢[PRAAx] nonzero (norm F A m))
    (base : Δ ⊢[PRAAx] rationalEq (norm F A m) (RationalScalarPowerGaussianEmbedding.power G (d*h)))
    (z : Δ ⊢[PRAAx] s.tests F m d A t q p D P) :
    Δ ⊢[PRAAx] (s.over F m d).check q p D P G h t := by
  dsimp only [tests] at z
  ipra_rcases z as ⟨obs,hs,live,red⟩
  have reg := regular_of_live hm len hf field hs live
  have hn := nonzero_comparison t hp hm len hf ha hs nz reg
  exact .andI obs (NormList.monic_test hp hd ht hm len hf ha hs base modulus red hn)

theorem scalar (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one m) (len : Δ ⊢[PRAAx] length F ≐ m)
    (hf : Δ ⊢[PRAAx] rowShape F m zero) (field : Δ ⊢[PRAAx] domain F m)
    (modulus : Δ ⊢[PRAAx] rows (var 0) F m)
    (hg : Δ ⊢[PRAAx] nonzero G)
    (z : Δ ⊢[PRAAx] s.tests F m one (constant G m) one q p D P) :
    Δ ⊢[PRAAx] (s.over F m one).check q p D P G m one := by
  refine s.check hp hm len hf field modulus (le_refl _) (le_refl _)
    (RationalMonicConstant.shape _ _) (nonzero_constant hp hm hf hg) ?_ z
  ipra_rw [one_mul m] using [subst_rationalEq,subst_power]
  exact RationalMonicConstant.scalar _ _ _ hm hf

theorem auxiliary (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one m) (len : Δ ⊢[PRAAx] length F ≐ m)
    (hf : Δ ⊢[PRAAx] rowShape F m zero) (field : Δ ⊢[PRAAx] domain F m)
    (modulus : Δ ⊢[PRAAx] rows (var 0) F m)
    (ha : Δ ⊢[PRAAx] rowShape A m zero) (nz : Δ ⊢[PRAAx] nonzero (norm F A m))
    (z : Δ ⊢[PRAAx] s.tests F m one A two q p D P) :
    Δ ⊢[PRAAx] (s.over F m one).check q p D P (norm F A m) one two := by
  dsimp only [tests] at z
  ipra_rcases z as ⟨obs,hs,live,red⟩
  have reg := regular_of_live hm len hf field hs live
  have hn := nonzero_comparison two hp hm len hf ha hs nz reg
  exact .andI obs (NormList.same_field_test hp Common.one_le_two hm len hf ha hs
    (rationalEq_refl _) modulus red hn)

#print axioms check
#print axioms scalar
#print axioms auxiliary

end MonicSlots
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
