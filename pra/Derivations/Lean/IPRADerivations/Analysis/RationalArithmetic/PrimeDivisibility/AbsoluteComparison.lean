import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm

/-! # Absolute comparison by all prime valuations

For nonzero rational codes, pointwise ordering of valuations gives divisibility of the absolute cross products. In
particular, identical valuations give identical absolute values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialLcm (dvd_of_all_val_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open RationalNormalForm (denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf subst_numeratorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y : PTm n}

def absCross (x y : PTm n) := zabs (numeratorOf x) * denominatorOf y

@[simp] theorem subst_absCross {m : ℕ} (σ : Fin n → PTm m) (x y : PTm n) :
    Syn.subst σ (absCross x y) = absCross (Syn.subst σ x) (Syn.subst σ y) := by
  simp only [absCross,PTm.subst_mul,subst_zabs,subst_numeratorOf,subst_denominatorOf]

theorem absCross_positive (y : PTm n) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] le one (absCross x y) :=
  Common.one_le_mul _ _ hx (denominator_positive _)

theorem absCross_dvd (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (value (var 0) (Syn.shift x)) (value (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] dvd (absCross x y) (absCross y x) := by
  apply dvd_of_all_val_le (Common.pos_of_one_le (absCross_positive y hx))
    (Common.pos_of_one_le (absCross_positive x hy))
  ipra_enter [bit] with [hx,hy] using [subst_val,subst_absCross,subst_nonzero]
  have hp := prime_of_isP bit
  have cross (a b : PTm (n+1)) (ha : _ ⊢[PRAAx] nonzero a) :=
    val_mul hp (Common.pos_of_one_le ha) (Common.pos_of_one_le (denominator_positive b))
  exact le_congr (cross _ _ hx).eqSymm (cross _ _ hy).eqSymm (h.allOpen.wk.impE hp)

theorem absCross_le (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (value (var 0) (Syn.shift x)) (value (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (absCross x y) (absCross y x) :=
  dvd_le' (Common.pos_of_one_le (absCross_positive y hx)) (absCross_dvd hx hy h)
    (Common.pos_of_one_le (absCross_positive x hy))

theorem absCross_eq (hx : Γ ⊢[PRAAx] nonzero x) (hy : Γ ⊢[PRAAx] nonzero y)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      ZT.eq (value (var 0) (Syn.shift x)) (value (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] absCross x y ≐ absCross y x := by
  refine le_antisymm (absCross_le hx hy ?_) (absCross_le hy hx ?_)
  · ipra_enter [hp]
    exact le_congr (.eqRefl _) (h.allOpen.wk.impE hp) (le_refl _)
  · ipra_enter [hp]
    exact le_congr (.eqRefl _) (h.allOpen.wk.impE hp).eqSymm (le_refl _)

#print axioms absCross_dvd
#print axioms absCross_le
#print axioms absCross_eq

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
