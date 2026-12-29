import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalSignedPrimeRate

/-! # Pointwise bounds for signed prime prices

A signed bound on the exponent controls the contribution at the lower
harmonic endpoint. Its positive part also bounds the rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open HarmonicDyadic (harmonicLogNumerator)
open Primes (prime)
open Products (fact)
open Valuation (isP isP_01 isP_of_prime prime_of_isP)

private theorem weighted_parts {n : ℕ} {Γ : List (Fm PTm n)}
    (t r s u v : PTm n) {D a b : PTm n}
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D * (⟨r,s⟩ : ZT n) + ZT.ofNat b) (ZT.ofNat a)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D *
      (⟨t*(monus r s * (u+v)), t*(monus s r * u)⟩ : ZT n) + ZT.ofNat (t*(b*u)))
      (ZT.ofNat (t*(a*(u+v)))) := by
  have cap : Γ ⊢[PRAAx] le (D*r) (D*s+a) := by
    refine le_of_comb (zsl h + 𝔞 b) ?_ (by znn)
    ipra_close
  have pos := le_congr (Common.monus_scale r s D) (.eqRefl a) (Order.monus_le_of_le_add cap)
  ipra_zle 𝔞 t * (𝔞 u * zsl h + 𝔞 v * sl pos) with
    -𝔞 (t*D*u) * natEq (monus_max (Γ := Γ) r s)

variable {Γ : List (Fm PTm 1)} (f : ZT 2) (B L : PTm 1) {p D a b : PTm 1}

theorem primeSignedPrices_at (p : PTm 1) :
    let r := inst2 f.pos p (var 0)
    let s := inst2 f.neg p (var 0)
    (primeSignedPrices f B L).val p (var 0) =
      ⟨isP p * (monus r s * harmonicUpper p B L),
        isP p * (monus s r * (B*harmonicLogNumerator B p (fact L)))⟩ := by
  simp only [ZB.val,primeSignedPrices,inst2,↓FactorVector.subst_isP,harmonicUpper,
    harmonicLogNumerator,Harmonic.S,fact,PTm.subst_mul,PTm.subst_monus,PTm.subst_add,
    subst_ap2,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,subst_shift_unary]

theorem primeSignedPrices_zero (hp : Γ ⊢[PRAAx] isP p ≐ zero) :
    Γ ⊢[PRAAx] ZT.eq ((primeSignedPrices f B L).val p (var 0)) (ZT.ofNat zero) := by
  rw [primeSignedPrices_at]
  exact congrAdd (mul_eq_zero_of_left hp) (mul_eq_zero_of_left hp).eqSymm

theorem primeSignedPrices_masked
    (h : Γ ⊢[PRAAx] prime p ⟶ zle (ZT.ofNat D * f.subst ![p,var 0] + ZT.ofNat b) (ZT.ofNat a)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D * (primeSignedPrices f B L).val p (var 0) +
      ZT.ofNat (isP p * (b*(B*harmonicLogNumerator B p (fact L)))))
      (ZT.ofNat (isP p * (a*harmonicUpper p B L))) := by
  ipra_cases isP_01 p as [no,yes] with [h]
  · have z := primeSignedPrices_zero f B L no
    ipra_zle 0 with
      (𝔞 (a*harmonicUpper p B L) - 𝔞 (b*(B*harmonicLogNumerator B p (fact L)))) * natEq no -
        𝔞 D * ZT.toZ_eq z
  · rw [primeSignedPrices_at]
    exact weighted_parts (isP p) (inst2 f.pos p (var 0)) (inst2 f.neg p (var 0))
      (B*harmonicLogNumerator B p (fact L)) (fact L) (h.impE (prime_of_isP yes))

theorem primeSignedPrices_majorant (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D * f.subst ![p,var 0] + ZT.ofNat b) (ZT.ofNat a)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D * (primeSignedPrices f B L).val p (var 0) +
      ZT.ofNat (b*(B*harmonicLogNumerator B p (fact L)))) (ZT.ofNat (a*harmonicUpper p B L)) := by
  have m := primeSignedPrices_masked f B L (p := p) (D := D) (a := a) (b := b) (.impI h.wk)
  ipra_zle zsl m with
    (𝔞 (b*(B*harmonicLogNumerator B p (fact L))) - 𝔞 (a*harmonicUpper p B L)) * natEq (isP_of_prime hp)

#print axioms primeSignedPrices_at
#print axioms primeSignedPrices_zero
#print axioms primeSignedPrices_masked
#print axioms primeSignedPrices_majorant

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
