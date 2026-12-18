import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMass
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorialSupport

/-! # Read the mass of nonnegative charges from their harmonic price

For every prime the harmonic increment from M to pM contains the
first doubling block. Its M summands are each at least 1/(2M) on the
factorial grid. Consequently twice the weighted sum covers the raw mass,
without any dependence on the number of primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open FactorialSupport (divides_factorial)
open Harmonic (S hB tail_lower)
open Primes (prime)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainFold (weighted)
open Valuation (isP isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M L N x p : PTm n}

theorem twice_log (hm : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] le (M*p) L) :
    Γ ⊢[PRAAx] le (fact L) (two*logNum M (fact L) p) := by
  let F := fact L
  have d : Γ ⊢[PRAAx] le (M+M) (M*p) := le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left M hp)
  have high := SumReindex.sum_le_bound (Γ := Γ) (x := F) hB d
  have low := tail_lower (Γ := Γ) (M := M) (d := M) F (le_refl (M+M))
  have pos := le_trans hm (le_add_right M M)
  have eq := eq_of_dvd' (Common.pos_of_one_le pos) (divides_factorial L _ (le_trans d hl) pos)
  have e := Common.le_add_monus (Γ := Γ) (S (M*p) F) (S M F)
  unfold logNum
  ipra_le! with [high,low,eq,e]

def unsignedRows (B : ZB) (N x : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  prime (var 0) ⟶ inst2 B.neg (var 0) (Syn.shift x) ≐ zero)

ipra_subst unsignedRows [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem unsigned_nat (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] unsignedRows (ZB.ofNat f) N x := by
  unfold unsignedRows
  ipra_enter [_hi,_hp] using [ZB.ofNat,inst2]
  exact .eqRefl _

private theorem row (u v p W : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*p) L)
    (hz : Γ ⊢[PRAAx] prime p ⟶ v ≐ zero) (hw : Γ ⊢[PRAAx] W ≐ log M L p) :
    Γ ⊢[PRAAx] le (fact L*(v*isP p+u*isP p)+two*(v*W)) (two*(u*W)) := by
  unfold log at hw
  ipra_cases (isP_01 p) as [no,yes] with [hm,hl,hz,hw]
  · have w := hw.eqTrans (mul_eq_zero_of_left no)
    ipra_rw [w,no]
    ipra_le!
  have hp := prime_of_isP yes
  have w := hw.eqTrans ((congrMul yes (.eqRefl _)).eqTrans (one_mul _))
  ipra_rw [hz.impE hp,w,yes]
  ipra_le 𝔞 u*sl (twice_log hm hp.andE₁ hl)

theorem mass_of_unsigned (B : ZB) (w : PTm 2)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*N) L)
    (h : Γ ⊢[PRAAx] unsignedRows B N x) (logs : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (fact L*size B N x)) (ZT.ofNat two*(weighted B w).sum N x) := by
  let a := (weighted B w).sum N x
  have pay : Γ ⊢[PRAAx] le (fact L*size B N x+two*a.neg) (two*a.pos) := by
    unfold size a ZB.sum weighted
    ipra_sum_lin on N [hi] with [hm,hl] using [fact,subst_ap2]
    have logAt := logs.allOpen.wk.impE hi
    have absent := h.allOpen.wk.impE hi
    have maskAt (i y : PTm (n+1)) : inst2 mask i y = isP i := by
      simp only [mask,inst2,FactorVector.subst_isP,Syn.subst_var,Matrix.cons_val_zero]
    simp only [maskAt]
    exact row _ _ _ _ hm (le_trans (mul_le_mul_left _ (le_of_lt hi)) hl) absent logAt
  refine zle_of_comb (sl pay) ?_ (by znn)
  rw [ZT.toZ_mul]
  simp only [ZT.toZ_ofNat]
  simp only [ZT.toZ,sl_def,a]
  ipra_simps
  ring

#print axioms twice_log
#print axioms unsigned_nat
#print axioms mass_of_unsigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight
