import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues

/-! # Valuation sums of pointwise ratios -/

set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalProductValues

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (divide subst_divide)
open RationalPrimeValuation (value subst_value)
open RationalPrimeValuationOrder (value_divide)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {p N x y : PTm n}

def quotients (f g : PTm 2) : PTm 2 :=
  divide (inst2 f (var 0) (fstT (var 1))) (inst2 g (var 0) (sndT (var 1)))

theorem quotients_at (f g : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (quotients f g) i (pairT x y) ≐ divide (inst2 f i x) (inst2 g i y) := by
  unfold quotients
  rw [inst2,subst_divide]
  simp only [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_divide]

theorem value_quotient {i : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] ZT.eq (value p (inst2 (quotients f g) i (pairT x y)))
      (value p (inst2 f i x) - value p (inst2 g i y)) := by
  ipra_rw [quotients_at] using [subst_value]
  exact (value_divide _ _ _ hp (regular_at hf hi) (regular_at hg hi)).andE₂

theorem total_quotients (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] regular f N x) (hg : Γ ⊢[PRAAx] regular g N y) :
    Γ ⊢[PRAAx] ZT.eq (total (quotients f g) p N (pairT x y))
      (total f p N x - total g p N y) := by
  ipra_induct_upto N using [subst_total,subst_pairT,ZT.subst_sub]
  · apply ZT.derive
    simp only [total,ZB.toZ_sum_zero,ZT.toZ_sub,sub_self]
  · ipra_step [ih,hi] with [hp,hf,hg] using [subst_prime,subst_regular,subst_total,
      subst_pairT,ZT.subst_sub]
    ipra_scope i _ Δ shifting [p, x, y]
    ipra_zlc [i, Δ, p', x', y', Syn.shift]
      (total_succ (Γ := Δ) (quotients f g) p' i (pairT x' y')) +
      ih + (value_quotient hp hf hg hi) -
      (total_succ (Γ := Δ) f p' i x') + (total_succ (Γ := Δ) g p' i y')

#print axioms quotients_at
#print axioms value_quotient
#print axioms total_quotients

end LeanProofs.IPRA.Analysis.RationalProductValues
