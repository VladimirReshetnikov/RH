import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.BinomialLcm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Foundations.FiniteHausdorff
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LogicTactics

/-! # The least integer satisfying a family of prime-power tests

At each prime below the cutoff take the maximum exponent across
the rows. This also works for no rows and for an empty prime range. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerMaximum

open_ipra
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (maximum_bound)
open BinomialLcm (PE PE_pos val_PE inst2_XE dvd_of_all_val_le)
open FactorVector (subst_val)
open Fermat (subst_prime)
open Primes (prime)
open Totatives (sg_le)
open Valuation (val isP_of_prime prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m N p i D x : PTm n}

def exponents (T : PTm 2) :=
  finiteMaximum T (fstT (var 1 : PTm 2)) (pairT (var 0) (sndT (var 1)))

def product (T : PTm 2) (m N x : PTm n) :=
  ap2 (prodF (PE (exponents T))) N (pairT m x)

ipra_subst product [subst_ap2,subst_pairT]

theorem positive (T : PTm 2) (m N x : PTm n) :
    Γ ⊢[PRAAx] le one (product T m N x) :=
  Common.one_le_of_pos (PE_pos _ _ _)

theorem valuation (T : PTm 2) (m x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] val p (product T m N x) ≐ finiteMaximum T m (pairT p x) := by
  have read := val_PE hp (exponents T) N (pairT m x)
  rw [inst2_XE] at read
  have ex : Γ ⊢[PRAAx] inst2 (exponents T) p (pairT m x) ≐ finiteMaximum T m (pairT p x) := by
    simp only [inst2,exponents,subst_finiteMaximum,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw [fst_pair m x,snd_pair m x] using [subst_finiteMaximum,subst_pairT]
  have on := Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ hn)
  exact read.eqTrans ((congrMul ((congrMul (isP_of_prime hp) ex).eqTrans (one_mul _)) on).eqTrans
    (Common.mul_one_right _))

theorem covers (T : PTm 2) (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] lt p N) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] le (inst2 T i (pairT p x)) (val p (product T m N x)) :=
  le_congr (.eqRefl _) (valuation T m x hp hn).eqSymm (finiteMaximum_at T hi)

def bounds (T : PTm 2) (m N x D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      le (inst2 T (var 1) (pairT (var 0) (Syn.shift (Syn.shift x))))
        (val (var 0) (Syn.shift (Syn.shift D)))))

ipra_subst bounds [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_inst2,subst_pairT,subst_val]

theorem bounds_at {T : PTm 2} (h : Γ ⊢[PRAAx] bounds T m N x D)
    (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] lt p N) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (inst2 T i (pairT p x)) (val p D) := by
  unfold bounds at h
  have row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      le (inst2 T (Syn.shift i) (pairT (var 0) (Syn.shift x))) (val (var 0) (Syn.shift D))) := by
    ipra_elim h at i with [hi] using [LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
      subst_prime,subst_inst2,subst_pairT,subst_val]
  ipra_elim row at p with [hn,hp] using [subst_prime,subst_inst2,subst_pairT,subst_val]

theorem minimal {T : PTm 2} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounds T m N x D) :
    Γ ⊢[PRAAx] dvd (product T m N x) D := by
  refine dvd_of_all_val_le (PE_pos _ _ _) (Common.pos_of_one_le hd) ?_
  ipra_enter [on] with [h] using [subst_val,subst_bounds,subst_ap2,subst_pairT]
  ipra_scope p sh Δ shifting [m,N,x,D]
  have hp := prime_of_isP on
  ipra_cases lt_or_le p N' as [hn,late] with [hp,h]
  · refine le_congr (valuation T m' x' hp hn).eqSymm (.eqRefl _) ?_
    refine maximum_bound _ _ _ _ ?_
    ipra_enter [hi] with [hp,h,hn] using [subst_prime,subst_bounds,subst_pairT,subst_val]
    exact bounds_at h hi hn hp
  · have read := val_PE hp (exponents T) N' (pairT m' x')
    have eq := read.eqTrans (mul_eq_zero_of_right (sg_le late))
    exact le_congr eq.eqSymm (.eqRefl _) (zero_le _)

#print axioms positive
#print axioms valuation
#print axioms covers
#print axioms minimal

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerMaximum
