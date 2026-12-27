import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicRatio
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Foundations.SignedSums

/-! # Harmonic bounds for products with signed prime exponents

Cancel common copies of each prime before applying the harmonic bound.
Only a positive net exponent incurs an endpoint error. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FactorVector (f_zero f_one)
open HarmonicDyadic (harmonicLogNumerator)
open PrimePowerProduct (body body_at)
open Products (fact)
open RationalPrimeValuation (prescribed)
open RationalSupMetric (numeratorOf denominatorOf)
open Valuation (isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem restore_powers (a b : PTm n) {p D : PTm n} {c : ZT n}
    (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] under (pw p (monus a b)) (pw p (monus b a)) D c) :
    Γ ⊢[PRAAx] under (pw p a) (pw p b) D c := by
  refine under_mono (.andI (pw_one_le hp a) (pw_one_le hp b)) h ?_
  have e := (add_comm a (monus b a)).eqTrans
    ((monus_max (Γ := Γ) b a).eqTrans (add_comm _ _))
  have cross := (pw_add p a (monus b a)).eqSymm.eqTrans
    ((congrAp2 powF e (.eqRefl p)).eqTrans (pw_add _ _ _))
  exact le_congr (.eqRefl _) cross (le_refl _)

private theorem mask_one (a b u v : PTm n) {t : PTm n} (ht : Γ ⊢[PRAAx] t ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a * ZT.ofNat u - ZT.ofNat b * ZT.ofNat v)
      ⟨t*(a*u),t*(b*v)⟩ := by
  ipra_lc (𝔞 (b*v) - 𝔞 (a*u)) * natEq ht

private theorem signed_factor (a b : PTm n) {p B L : PTm n}
    (hb : Γ ⊢[PRAAx] le one B) (fit : Γ ⊢[PRAAx] le (B*succ p) L) :
    Γ ⊢[PRAAx] under (pw p (isP p*a)) (pw p (isP p*b)) (B*fact L)
      ⟨isP p * (monus a b * harmonicUpper p B L),
        isP p * (monus b a * (B*harmonicLogNumerator B p (fact L)))⟩ := by
  have ht := Common.one_le_mul _ _ hb (GammaEulerMesh.factorial_positive L)
  ipra_cases isP_01 p as [no,yes] with [hb,fit,ht]
  · refine under_congr ht (f_zero no).eqSymm (f_zero no).eqSymm (.eqRefl _) ?_ (under_one _ ht)
    exact congrAdd (mul_eq_zero_of_left no).eqSymm (mul_eq_zero_of_left no)
  · have hp := le_trans Common.one_le_two (prime_of_isP yes).andE₁
    have rate := under_harmonic_powers (monus a b) (monus b a) hb hp hp fit fit
    exact under_congr ht (f_one yes).eqSymm (f_one yes).eqSymm (.eqRefl _)
      (mask_one _ _ _ _ yes) (restore_powers a b hp rate)

/-- At each prime use the upper harmonic endpoint for the positive part
of the exponent and the lower endpoint for its negative part. -/
def primeSignedPrices (f : ZT 2) (B L : PTm 1) : ZB :=
  let p : PTm 2 := var 0
  let m := Syn.shift B
  let l := Syn.shift L
  ⟨isP p * (monus f.pos f.neg * harmonicUpper p m l),
    isP p * (monus f.neg f.pos * (m*harmonicLogNumerator m p (fact l)))⟩

variable {Δ : List (Fm PTm 1)}

theorem under_signed_product (f : ZT 2) (N B L : PTm 1)
    (hb : Δ ⊢[PRAAx] le one B) (hl : Δ ⊢[PRAAx] le (B*N) L) :
    Δ ⊢[PRAAx] under (PrimePowerProduct.product f.pos (var 0) N)
      (PrimePowerProduct.product f.neg (var 0) N) (B*fact L)
      ((primeSignedPrices f B L).sum N (var 0)) := by
  refine under_natProd (body f.pos) (body f.neg) (primeSignedPrices f B L).pos
    (primeSignedPrices f B L).neg N (var 0) (B*fact L)
    (Common.one_le_mul _ _ hb (GammaEulerMesh.factorial_positive L)) ?_
  ipra_enter [hi] with [hb,hl] using [fact,subst_ap1]
  rw [body_at,body_at]
  simp only [inst2_vars]
  exact signed_factor f.pos f.neg hb (le_trans (mul_le_mul_left _ hi) hl)

theorem under_signed_prescribed (f : ZT 2) (N B L : PTm 1)
    (hb : Δ ⊢[PRAAx] le one B) (hl : Δ ⊢[PRAAx] le (B*N) L) :
    let X := prescribed f (var 0) N
    Δ ⊢[PRAAx] under (zabs (numeratorOf X)) (denominatorOf X) (B*fact L)
      ((primeSignedPrices f B L).sum N (var 0)) :=
  under_normalize (under_signed_product f N B L hb hl)

#print axioms under_signed_product
#print axioms under_signed_prescribed

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
