import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPair
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalComparison

/-! # Logarithmic bounds for signed exponents at finitely many primes

An upper bound on each valuation gives a comparison of absolute values.
The exponents and logarithmic rates in the comparison can be signed. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open RationalNormalForm (denominator_positive)
open RationalPolynomialDiagonal (pairedAmount)
open RationalPrimeValuation (absCross absCross_le prescribed prescribed_nonzero prescribed_at
  prescribed_outside subst_prescribed)
open RationalPrimeValuationOrder (zle_congr zle_refl)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D : PTm n} {a b : ZT n}

theorem under_scaled (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B C a)
    (hle : Γ ⊢[PRAAx] zle (a * ZT.ofNat D) (b * ZT.ofNat C)) :
    Γ ⊢[PRAAx] under A B D b := by
  have hd := Common.one_le_mul _ _ hC hD
  refine change_scale hd hD (under_weaken hd (change_scale hC hd h ?_) hle) ?_ <;>
    apply ZT.derive <;> simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul] <;> ring

theorem under_prescribed_compare (f g : ZT 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (f.subst ![var 0,Syn.shift x]) (g.subst ![var 0,Syn.shift x])))
    (rate : Γ ⊢[PRAAx] under (PrimePowerProduct.product g.pos x N)
      (PrimePowerProduct.product g.neg x N) D a) :
    let q := prescribed f x N
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a := by
  let u := prescribed f x N
  let v := prescribed g x N
  have nz := prescribed_nonzero (Γ := Γ) f x N
  have cmp : Γ ⊢[PRAAx] le (absCross u v) (absCross v u) := by
    refine absCross_le nz (prescribed_nonzero g x N) ?_
    ipra_enter [hp] using [u,v,subst_prescribed]
    have bound := h.allOpen.wk.impE hp
    ipra_cases lt_or_le (var 0) (Syn.shift N) as [early,late] with [hp,bound]
    · exact zle_congr (prescribed_at f _ _ hp early).eqSymm
        (prescribed_at g _ _ hp early).eqSymm (bound.impE early)
    · exact zle_congr (prescribed_outside f _ _ hp late).eqSymm
        (prescribed_outside g _ _ hp late).eqSymm (zle_refl _)
  exact under_mono (.andI nz (denominator_positive _)) (under_normalize rate)
    (le_congr (.eqRefl _) (mul_comm _ _) cmp)

theorem under_prescribed (f : ZT 2) (u : PTm 2) (x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (f.subst ![var 0,Syn.shift x]) (ZT.ofNat (inst2 u (var 0) (Syn.shift x)))))
    (rate : Γ ⊢[PRAAx] under (PrimePowerProduct.product u x N) one D a) :
    let q := prescribed f x N
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D a := by
  have p := Order.zero_lt_of_eq_succ (Γ := Γ) (PrimePowerProduct.positive zero x N)
  refine under_prescribed_compare f (ZT.ofNat u) x N ?_ ?_
  · simpa only [ZT.subst_ofNat,inst2] using h
  exact under_mono (.andI rate.andE₁.andE₁ p) rate
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right _ p))

theorem under_paired_amount (f : ZT 2) (u : PTm 2) (x N k : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
      zle (f.subst ![var 0,Syn.shift x]) (ZT.ofNat (inst2 u (var 0) (Syn.shift x)))))
    (rate : Γ ⊢[PRAAx] under (PrimePowerProduct.product u x N) one D a) :
    let q := pairedAmount f f x N k
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D (ZT.ofNat (two*k)*a) :=
  under_amount_pair k hd (under_prescribed f u x N h rate)

#print axioms under_scaled
#print axioms under_prescribed_compare
#print axioms under_prescribed
#print axioms under_paired_amount

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
