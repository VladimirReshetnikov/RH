import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeFactors

/-! # One prime budget for a family of signed heights

Every row may use different finite data. A common majorant at the
primes and a common archimedean bound suffice to price the whole
family. There is no condition on the entries at nonprimes. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Family

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_congr zle_refl zle_scale)
open LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle)
open LeanProofs.IPRA.Foundations.SignedWeightedColumns (matrix at_pair)
open Fermat (subst_prime)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column column_reads reads)
open Primes (prime)
open Valuation (isP_01 prime_of_isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def below (A : Family) (P : ZB) (i N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle ((weighted A.finite A.weight).val (Syn.shift i) (pairT (var 0) (Syn.shift x)))
      (P.val (var 0) (Syn.shift x)))

ipra_subst below [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_zle,ZB.subst_val]

private theorem weighted_at (A : Family) (w : PTm 2) (i p x : PTm n) :
    ZT.toZ Γ ((matrix A.finite A.weight w).rowBody.val p (pairT i x)) =
      ZT.toZ Γ (ZT.ofNat (inst2 w p x)*(weighted A.finite A.weight).val i (pairT p x)) := by
  rw [ZT.toZ_eq ((matrix A.finite A.weight w).rowBody_val _ _ _)]
  exact ZT.toZ_eq (at_pair _ _ _ _ _ _)

private theorem at_prime (A : Family) (P : ZB) (w : PTm 2) (i x M L p : PTm n)
    (price : Γ ⊢[PRAAx] inst2 w p x ≐ GRH.TerminalGainWeight.log M L p)
    (h : Γ ⊢[PRAAx] prime p ⟶ zle ((weighted A.finite A.weight).val i (pairT p x)) (P.val p x)) :
    Γ ⊢[PRAAx] zle ((matrix A.finite A.weight w).rowBody.val p (pairT i x))
      ((weighted P w).val p x) := by
  refine zle_congr (weighted_at _ _ _ _ _).symm (weighted_value _ _ _ _).symm ?_
  ipra_cases (isP_01 p) as [off,on] with [price,h]
  · have eq := price.eqTrans (mul_eq_zero_of_left off)
    refine zle_congr ?_ ?_ (zle_refl (ZT.ofNat zero))
    all_goals
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq eq,Q.mk_zero,map_zero]
      ring
  · exact zle_scale _ (h.impE (prime_of_isP on))

theorem weighted_below (A : Family) (P : ZB) (w : PTm 2) (i N x : PTm n)
    {M L : PTm n} (logs : Γ ⊢[PRAAx] reads w M L N x) (h : Γ ⊢[PRAAx] A.below P i N x) :
    Γ ⊢[PRAAx] zle ((matrix A.finite A.weight w).rowBody.sum N (pairT i x))
      ((weighted P w).sum N x) := by
  ipra_induct_upto N using [subst_zle,ZB.subst_sum]
  · refine zle_of_comb 0 ?_ (by znn)
    ipra_close [ZB.toZ_sum_zero]
  ipra_step [ih,hp] using [subst_zle,ZB.subst_sum]
  have pt := at_prime A P w (Syn.shift i) (Syn.shift x) _ _ _
    (logs.allOpen.wk.wk.impE hp) (h.allOpen.wk.wk.impE hp)
  refine zle_of_comb (zsl ih + zsl pt) ?_ (by znn)
  simp only [zsl_def,ZB.toZ_sum_succ,Syn.shift]
  ring

private theorem compare (u v w : PTm n) {a b a' b' H : ZT n}
    (price : Γ ⊢[PRAAx] zle (ZT.ofNat u*a+ZT.ofNat v*b) (ZT.ofNat w*H))
    (arch : Γ ⊢[PRAAx] zle a' a) (row : Γ ⊢[PRAAx] zle b' b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat u*a'+ZT.ofNat v*b') (ZT.ofNat w*H) := by
  ipra_zle zsl price + 𝔞 u*zsl arch + 𝔞 v*zsl row

def dominated (A : Family) (m N : PTm 1) (a : ZT 1) (P : ZB) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    zle (A.arch.val (var 0) (var 1)) (a.subst (fun i => var i.succ)) ⋏
    A.below P (var 0) (Syn.shift N) (var 1))

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L m : PTm 1} {a H : ZT 1} {P : ZB}

theorem each_of_bound (A : Family) (hw : s.w = column M L)
    (price : Δ ⊢[PRAAx] bound s a P H) (h : Δ ⊢[PRAAx] A.dominated m s.N a P) :
    Δ ⊢[PRAAx] A.each s m H := by
  unfold each factors
  unfold bound total at price
  ipra_enter [hi] with [price] using [subst_zle,ZT.subst_ofNat,ZT.subst_add,ZT.subst_mul,ZB.subst_sum]
  have row := h.allOpen.wk.impE hi
  ipra_scope i sh Ξ
  have logs := column_reads (Γ := Ξ) M L (Syn.shift s.N) (var 1)
  rw [← hw] at logs
  have localCost := weighted_below A P s.w _ _ _ logs row.andE₂
  exact compare _ _ _ price row.andE₁ localCost

#print axioms each_of_bound

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.Family
