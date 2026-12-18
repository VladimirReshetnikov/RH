import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AllowanceDenominator
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedValuations

/-! # The reserve after a least common adjustment

Paying the greater of the two deficits leaves the maximum of the
old right reserve, the excess of the left cost over the right cost
and zero. This formula applies at every prime, even when the prime
product measuring the reserve uses a different cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open PrimePowerProduct (product body_at)
open Primes (prime)
open RationalIntegerNormalization (positivePart positivePart_congr)
open Valuation (isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b z : ZT n}

private theorem paired_le (hz : Γ ⊢[PRAAx] zle (ZT.ofNat zero) z)
    (ha : Γ ⊢[PRAAx] zle a z) (hb : Γ ⊢[PRAAx] zle b z) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (pairedExponent a b)) z := by
  have sign := le_congr (zero_add _) (add_zero _) hz
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (positivePart z)) z :=
    (add_comm _ _).eqTrans ((eq_add_of_le sign).eqSymm.eqTrans (add_zero _).eqSymm)
  have m := paired_minimal a b (k := positivePart z) (by ipra_zle zsl ha with ZT.toZ_eq eq)
    (by ipra_zle zsl hb with ZT.toZ_eq eq)
  have h : Γ ⊢[PRAAx] zle (ZT.ofNat (pairedExponent a b)) (ZT.ofNat (positivePart z)) :=
    add_le_add_right zero m
  ipra_zle zsl h with -ZT.toZ_eq eq

theorem paired_reserve (a b z : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pairedExponent (z-b) (a-b)))
      (z-b + ZT.ofNat (pairedExponent (a-z) (b-z))) := by
  have pos (x : PTm n) : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat x) :=
    add_le_add_right zero (zero_le _)
  have h := paired_dominates (Γ := Γ) (a-z) (b-z)
  have r := paired_dominates (Γ := Γ) (z-b) (a-b)
  have m := paired_le (Γ := Γ) (a := a-z) (b := b-z)
    (z := b-z + ZT.ofNat (pairedExponent (z-b) (a-b))) (by ipra_zle zsl r.andE₁)
    (by ipra_zle zsl r.andE₂) (by ipra_zle zsl (pos (pairedExponent (z-b) (a-b))))
  refine le_antisymm (paired_le ?_ ?_ ?_) ?_
  · ipra_zle zsl h.andE₂
  · ipra_zle zsl (pos (pairedExponent (a-z) (b-z)))
  · ipra_zle zsl h.andE₁
  · change Γ ⊢[PRAAx] zle (z-b + ZT.ofNat (pairedExponent (a-z) (b-z)))
      (ZT.ofNat (pairedExponent (z-b) (a-b)))
    ipra_zle zsl m

theorem paired_reserve_of_shift {c e y : ZT n}
    (hc : Γ ⊢[PRAAx] ZT.eq c (ZT.ofNat (pairedExponent (a-z) (b-z))))
    (he : Γ ⊢[PRAAx] ZT.eq e (a-b)) (hy : Γ ⊢[PRAAx] ZT.eq y (b-c)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pairedExponent (z-b) e)) (z-y) := by
  have m : Γ ⊢[PRAAx] pairedExponent (z-b) e ≐ pairedExponent (z-b) (a-b) :=
    congrAdd (.eqRefl _) (congrMonus (positivePart_congr he) (.eqRefl _))
  have h := paired_reserve (Γ := Γ) a b z
  have eq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (pairedExponent (z-b) e))
      (ZT.ofNat (pairedExponent (z-b) (a-b))) := congrAdd m (.eqRefl _)
  apply ZT.derive
  rw [ZT.toZ_eq eq,ZT.toZ_eq h,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_sub,
    ZT.toZ_eq hy,ZT.toZ_sub,ZT.toZ_eq hc]
  ring

variable {Δ : List (Fm PTm 2)} (f g : ZT 2) (N : PTm 1)

theorem pairedScale_shift_exact (hp : Δ ⊢[PRAAx] prime (var 0))
    (out : Δ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶
      zle f (ZT.ofNat zero) ⋏ zle g (ZT.ofNat zero)) :
    Δ ⊢[PRAAx] ZT.eq (value (var 0) (Syn.shift (pairedScale f g (var 0) N)))
      (ZT.ofNat (pairedExponent f g)) := by
  have id₂ : (![var 0,var 1] : Fin 2 → PTm 2) = Syn.var := by
    funext i
    fin_cases i <;> rfl
  have same (v : ZT 2) : v.subst ![var 0,var 1] = v := by
    rw [id₂]
    simp only [ZT.subst,Syn.subst_id]
  simp only [Syn.shift,subst_pairedScale,Syn.subst_var]
  ipra_cases lt_or_le (var 0) (Syn.shift N) as [hi,large] with [hp,out]
  · have eq := pairedScale_exact f g (var 1) _ hp hi
    rw [same, same] at eq
    exact eq
  · have h := out.impE large
    have m := paired_minimal f g h.andE₁ h.andE₂
    have e := prescribed_outside (ZT.ofNat (pairedExponent f g)) (var 1) _ hp large
    have eq := le_antisymm m (zero_le _)
    exact e.eqTrans (congrAdd eq.eqSymm (.eqRefl _))

theorem reserve_product (r : ZT 2) {Θ : List (Fm PTm 1)}
    (h : Θ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ ZT.eq (ZT.ofNat (pairedExponent f g)) r)) :
    Θ ⊢[PRAAx] allowanceDenominator r (var 0) N ≐
      product (pairedExponent f g) (var 0) N := by
  apply prod_congr_bounded
  ipra_enter [_hi]
  rw [body_at,body_at,inst2_vars,inst2_vars]
  ipra_cases isP_01 (var 0) as [no,yes]
  · exact (FactorVector.f_zero no).eqTrans (FactorVector.f_zero no).eqSymm
  · have eq := h.allOpen.wk.wk.impE (prime_of_isP yes)
    exact congrAp2 powF (congrMul (.eqRefl _)
      ((positivePart_congr eq).eqSymm.eqTrans (monus_zero _))) (.eqRefl _)

#print axioms paired_reserve
#print axioms paired_reserve_of_shift
#print axioms pairedScale_shift_exact
#print axioms reserve_product

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
