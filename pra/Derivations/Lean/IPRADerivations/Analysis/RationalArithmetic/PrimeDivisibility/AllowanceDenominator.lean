import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Core.CertificateTactics

/-! # A reciprocal realizing local denominator allowances

For each prime below the bound, put the positive part of its signed
allowance into the denominator. At every prime where the allowance is
nonnegative, the reciprocal fits. This uses the entire allowance below
the bound and none of it above. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open PrimePowerProduct (product valuation positive subst_product)
open Primes (prime)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize
  positivePart subst_positivePart)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n} (f : ZT 2) (x N : PTm n)

def allowanceDenominator := product (positivePart f) x N
def unitFraction := normalize (ZT.ofNat one) (allowanceDenominator f x N)

ipra_subst allowanceDenominator [subst_product]
ipra_subst unitFraction [subst_normalize,ZT.subst_ofNat,subst_allowanceDenominator]

theorem denominator_positive : Γ ⊢[PRAAx] le one (allowanceDenominator f x N) :=
  Order.zero_lt_of_eq_succ (positive _ _ _)

theorem unitFraction_value (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (unitFraction f x N) ⋏
      ZT.eq (-value p (unitFraction f x N)) (ZT.ofNat (val p (allowanceDenominator f x N))) := by
  have hd := denominator_positive (Γ := Γ) f x N
  have r := value_of_representation p _ _ (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat _).eqSymm (le_refl one)) hd (normalize_preserves_value _ _ hd)
  have hz := (ValuationMul.val_congr (Γ := Γ) p (zabs_ofNat one)).eqTrans (ValuationMul.val_one hp.andE₁)
  refine .andI r.andE₁ (ZT.derive ?_)
  unfold unitFraction
  rw [ZT.toZ_neg,ZT.toZ_eq r.andE₂]
  have e := natEq hz
  rw [ZT.toZ_ofNat]
  simp only [ZT.toZ,e,Q.mk_zero,map_zero]
  ring

theorem unitFraction_nonzero : Γ ⊢[PRAAx] nonzero (unitFraction f x N) :=
  (unitFraction_value f x N PhiLower.prime_two).andE₁

theorem unitFraction_at (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (f.subst ![p,x])) :
    Γ ⊢[PRAAx] ZT.eq (-value p (unitFraction f x N)) (f.subst ![p,x]) := by
  let t := f.subst ![p,x]
  have sign : Γ ⊢[PRAAx] le t.neg t.pos := le_congr (zero_add _) (add_zero _) hz
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (positivePart t)) t :=
    (add_comm _ _).eqTrans ((eq_add_of_le sign).eqSymm.eqTrans (add_zero _).eqSymm)
  have atp : Γ ⊢[PRAAx] val p (allowanceDenominator f x N) ≐ positivePart t := by
    simpa only [allowanceDenominator,inst2,subst_positivePart,t] using
      (valuation (positivePart f) x N hp).andE₁.impE hi
  apply ZT.derive
  rw [ZT.toZ_eq (unitFraction_value f x N hp).andE₂,← ZT.toZ_eq eq,ZT.toZ_ofNat,ZT.toZ_ofNat,natEq atp]

theorem unitFraction_fits (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (f.subst ![p,x])) :
    Γ ⊢[PRAAx] zle (-value p (unitFraction f x N)) (f.subst ![p,x]) := by
  ipra_cases lt_or_le p N as [hi,large] with [hp,hz]
  · exact le_congr (.eqRefl _) (unitFraction_at f x N hp hi hz) (le_refl _)
  · have zeroVal : le N p :: Γ ⊢[PRAAx] ZT.eq (-value p (unitFraction f x N)) (ZT.ofNat zero) := by
      apply ZT.derive
      rw [ZT.toZ_eq (unitFraction_value f x N hp).andE₂,ZT.toZ_ofNat,ZT.toZ_ofNat]
      exact natEq ((valuation (positivePart f) x N hp).andE₂.impE large)
    ipra_zle zsl hz with -ZT.toZ_eq zeroVal

theorem unitFraction_residual (a b : ZT 2) (N : PTm 1) {Δ : List (Fm PTm 2)}
    (hp : Δ ⊢[PRAAx] prime (var 0)) (h : Δ ⊢[PRAAx] zle b a) :
    Δ ⊢[PRAAx] zle (-value (var 0) (Syn.shift (unitFraction (a-b) (var 0) N))) (a-b) := by
  have same : (![var 0,var 1] : Fin 2 → PTm 2) = Syn.var := by
    funext i
    fin_cases i <;> rfl
  have eq : (a-b).subst ![var 0,var 1] = a-b := by
    rw [same]
    simp only [ZT.subst,Syn.subst_id]
  have hz : Δ ⊢[PRAAx] zle (ZT.ofNat zero) ((a-b).subst ![var 0,var 1]) := by
    rw [eq]
    ipra_zle zsl h
  have t := unitFraction_fits (a-b) (var 1) (Syn.shift N) hp hz
  rw [eq] at t
  simp only [Syn.shift,subst_unitFraction,Syn.subst_var]
  exact t

#print axioms denominator_positive
#print axioms unitFraction_value
#print axioms unitFraction_at
#print axioms unitFraction_fits
#print axioms unitFraction_residual

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
