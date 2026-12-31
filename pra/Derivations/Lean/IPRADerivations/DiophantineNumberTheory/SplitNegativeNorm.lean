import IPRADerivations.Algebra.HermitianForms
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.Rec2Tactic
import IPRADerivations.DiophantineNumberTheory.SignedRemainders

/-! # A quadratic element of norm −1 at split primes

For β² = β − T the norm of 1 − xβ is 1 − x + Tx². Iterating
x ↦ 2 + Tx² from zero gains a factor of T at each step. After k
steps the norm is −1 modulo every positive divisor of T^k. This
also works at p = 2 and at precision k = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SplitNegativeNorm

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Algebra.HermitianForms (norm)
open SignedEuclidean (remainder same_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def step (T x : PTm n) := one + one + x*x*T

def iterate (T k : PTm n) := ap2 (rec2 zero (step (var 2) (var 1))) k T

ipra_subst iterate [subst_ap2]

private theorem advance (T k : PTm n) :
    Γ ⊢[PRAAx] iterate T (succ k) ≐ step T (iterate T k) := by
  ipra_rec2 [step]

private theorem gain (T : PTm n) {x y M : PTm n}
    (h : Γ ⊢[PRAAx] rem x M ≐ rem y M) :
    Γ ⊢[PRAAx] rem (step T x) (M*T) ≐ rem (step T y) (M*T) := by
  apply Division.rem_add_congr_all (.eqRefl _)
  exact (Division.rem_scale_right T (x*x) M).eqTrans
    ((congrMul (Division.rem_mul_congr_all h h) (.eqRefl T)).eqTrans
      (Division.rem_scale_right T (y*y) M).eqSymm)

theorem consecutive (T k : PTm n) :
    Γ ⊢[PRAAx] rem (iterate T (succ k)) (pw T k) ≐ rem (iterate T k) (pw T k) := by
  ipra_induct k using [subst_iterate,pw,rem]
  · have e := pw_zero (Γ := Γ) T
    exact (congrAp2 remF (.eqRefl _) e).eqTrans ((Division.rem_by_one _).eqTrans
      ((congrAp2 remF (.eqRefl _) e).eqTrans (Division.rem_by_one _)).eqSymm)
  · ipra_step [ih] using [subst_iterate,pw,rem]
    ipra_scope i sh Δ shifting [T]
    have e := pw_succ (Γ := Δ) T' i
    exact (congrAp2 remF (advance T' (succ i)) e).eqTrans
      ((gain T' ih).eqTrans (congrAp2 remF (advance T' i) e).eqSymm)

private theorem fixed (T M k : PTm n) (hd : Γ ⊢[PRAAx] dvd M (pw T k)) :
    let x := rem (iterate T k) M
    Γ ⊢[PRAAx] rem (step T x) M ≐ rem x M := by
  have h := Division.rem_rem_of_factor (x := iterate T k) (Γ := Γ) (Common.mul_one_right' M)
  have e := rem_congr_of_dvd hd (consecutive T k)
  exact (Division.rem_add_congr_all (.eqRefl (rem (one + one) M))
    (Division.rem_mul_congr_all (Division.rem_mul_congr_all h h) (.eqRefl (rem T M)))).eqTrans
    ((rem_of_eq (advance T k).eqSymm).eqTrans (e.eqTrans h.eqSymm))

def imagPart (T p k : PTm n) := -ZT.ofNat (rem (iterate T k) (pw p k))

ipra_subst imagPart [ZT.subst_neg,ZT.subst_ofNat,rem,pw,subst_ap2,subst_iterate]

def unit (T p k : PTm n) : QT n := ⟨ZT.ofNat one, imagPart T p k⟩

theorem subst_unit {m : ℕ} (σ : Fin n → PTm m) (T p k : PTm n) :
    (⟨(unit T p k).re.subst σ, (unit T p k).im.subst σ⟩ : QT m) =
      unit (Syn.subst σ T) (Syn.subst σ p) (Syn.subst σ k) := by
  simp only [unit,subst_imagPart,ZT.subst_ofNat,one,PTm.subst_succ,PTm.subst_zero]

private theorem norm_at (T M x : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (h : Γ ⊢[PRAAx] rem (step T x) M ≐ rem x M) :
    Γ ⊢[PRAAx] remainder (norm (-ZT.ofNat T) (ZT.ofNat one) ⟨ZT.ofNat one,-ZT.ofNat x⟩) M
      ≐ remainder (-ZT.ofNat one) M := by
  refine same_residue M _ _ (ZT.ofNat (quo (step T x) M) - ZT.ofNat (quo x M)) hm ?_
  simp only [norm,step] at *
  ipra_lc natEq (Division.add_mul_eq_of_rem_eq h)

theorem norm_negative (T p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] dvd p T) :
    Γ ⊢[PRAAx] remainder (norm (-ZT.ofNat T) (ZT.ofNat one) (unit T p k)) (pw p k)
      ≐ remainder (-ZT.ofNat one) (pw p k) :=
  norm_at T _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (fixed T _ k (Common.pw_dvd_of_dvd k ht))

#print axioms subst_iterate
#print axioms consecutive
#print axioms subst_imagPart
#print axioms subst_unit
#print axioms norm_negative

end LeanProofs.IPRA.DiophantineNumberTheory.SplitNegativeNorm
