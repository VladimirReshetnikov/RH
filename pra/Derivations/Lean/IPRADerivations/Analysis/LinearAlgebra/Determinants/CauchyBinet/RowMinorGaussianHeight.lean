import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.RowMinorRamifiedPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalPrimeCharges
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

/-!
# Finite height from the actual Gaussian minor and its computed charges

Read the computed ramified, inert and split contributions on the
original nonzero retained minor. Use a finite table of upper charge
bounds and the cleared archimedean inequality. No local profile or
prime-power root certificate is a premise of the resulting comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRowMinorHeight

open_ipra
open GaussianRowMinorInertPrimeValuation (retainedMinor)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMinorSupport (minorSupportBit minor_nonzero_of_support)
open GaussianRationalPrimeCharges (computedValuation squared_norm_valuation)
open GaussianRationalHorner (canonical qzero)
open GaussianScalarDeterminant (scalar_det_canonical)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open RationalPrimeValuation (value nonzero)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight
  (signedCap signedBounds signed_rational_height powerCaps numeratorProduct denominatorProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retained_minor_valuation (A b N j p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one) :
    let q := retainedMinor A b N j
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (computedValuation p q) :=
  squared_norm_valuation p (retainedMinor A b N j) hp (scalar_det_canonical _ _)
    (minor_nonzero_of_support hs)

theorem retained_minor_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 4) ⟶ minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      nonzero (qnormSq q) ⋏ ZT.eq (value (var 4) (qnormSq q)) (computedValuation (var 4) q)) :=
  closeUniv 5 (.impI (.impI (retained_minor_valuation _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

/-- The bound reads the calculated residue-weighted valuation. Its
upper exponent uses the degree two of the Gaussian coefficient field. -/
def chargeBounds (q T C S : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift C) ⟶ prime (var 0) ⟶
    zle (- (ZT.ofNat (Syn.shift S) * computedValuation (var 0) (Syn.shift q)))
      (ZT.ofNat two * signedCap (Syn.shift T) (var 0)))

private theorem signed_bounds_of_charge_bounds (q T C S : PTm n)
    (hc : Γ ⊢[PRAAx] canonical q) (hn : Γ ⊢[PRAAx] neg (q ≐ qzero))
    (h : Γ ⊢[PRAAx] chargeBounds q T C S) :
    Γ ⊢[PRAAx] signedBounds T C (qnormSq q) S two := by
  ipra_enter [hi,hp] with [hc,hn] using [GaussianRationalHorner.subst_canonical,
    GaussianRationalHorner.subst_qzero, subst_qnormSq]
  have he := ZT.toZ_eq (squared_norm_valuation _ _ hp hc hn).andE₂
  refine PolynomialBisection.zle_congr ?_ rfl ((h.allOpen.wk2.impE hi).impE hp)
  simp only [Syn.shift, ZT.toZ_neg, ZT.toZ_mul, he]

/-- The original retained minor supplies one squared norm throughout
both sides of the finite height comparison. -/
theorem retained_minor_finite_height (A b N j T C S U V : PTm n)
    (hs : Γ ⊢[PRAAx] minorSupportBit A b N j ≐ one)
    (hc : Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq (retainedMinor A b N j)) S)) C)
    (hb : Γ ⊢[PRAAx] chargeBounds (retainedMinor A b N j) T C S)
    (ha : Γ ⊢[PRAAx] le (V * zabs (numeratorOf (power (qnormSq (retainedMinor A b N j)) S)))
      (U * denominatorOf (power (qnormSq (retainedMinor A b N j)) S))) :
    Γ ⊢[PRAAx] le (V * denominatorProduct (powerCaps T C two) C)
      (U * numeratorProduct (powerCaps T C two) C) := by
  have h := (retained_minor_valuation A b N j two prime_two hs).andE₁
  exact signed_rational_height _ _ _ _ _ _ _ h hc
    (signed_bounds_of_charge_bounds _ _ _ _ (scalar_det_canonical _ _) (minor_nonzero_of_support hs) hb) ha

theorem retained_minor_finite_height_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (minorSupportBit (var 0) (var 1) (var 2) (var 3) ≐ one ⟶
      let q := retainedMinor (var 0) (var 1) (var 2) (var 3)
      lt (denominatorOf (power (qnormSq q) (var 6))) (var 5) ⟶
      chargeBounds q (var 4) (var 5) (var 6) ⟶
      le (var 8 * zabs (numeratorOf (power (qnormSq q) (var 6))))
        (var 7 * denominatorOf (power (qnormSq q) (var 6))) ⟶
      le (var 8 * denominatorProduct (powerCaps (var 4) (var 5) two) (var 5))
        (var 7 * numeratorProduct (powerCaps (var 4) (var 5) two) (var 5))) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (retained_minor_finite_height _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianRowMinorHeight

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorGaussianHeight

export LeanProofs.IPRA.Analysis.GaussianRowMinorHeight
  (retained_minor_valuation retained_minor_valuation_closed chargeBounds
   retained_minor_finite_height retained_minor_finite_height_closed)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMinorGaussianHeight
