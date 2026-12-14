import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OrderProduct
import IPRADerivations.Probability.UnionUtility
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # A computed unit of maximal order

Maximize the order over the residues of an arbitrary modulus N ≥ 2,
replacing nonunits by one. The order of any unit, even one given by
an unreduced representative, is bounded by this maximum. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports
open LeanProofs.IPRA.Probability.UnionUtility (Ag argmax)
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord mu order_cong pw_rem_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides (order_dvd_of_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] theorem subst_ord {m : ℕ} (σ : Fin n → PTm m) (a N : PTm n) :
    Syn.subst σ (ord a N) = ord (Syn.subst σ a) (Syn.subst σ N) := by
  simp only [ord,mu,Search.mu,Totient.phi,subst_ap2,subst_pairT,ConciseIPRA.PTm.subst_succ]

@[simp] theorem subst_unitRepresentative {m : ℕ} (σ : Fin n → PTm m) (i N : PTm n) :
    Syn.subst σ (Euler.hv i N) = Euler.hv (Syn.subst σ i) (Syn.subst σ N) := by
  simp only [Euler.hv,PTm.subst_add,PTm.subst_mul,PTm.subst_monus,subst_eqb,gcd,
    subst_ex2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

def orderScore : PTm 2 := ord (Euler.hv (var 0) (var 1)) (var 1)

def maximalUnit (N : PTm n) := Euler.hv (Ag orderScore N N) N

@[simp] theorem subst_maximalUnit {m : ℕ} (σ : Fin n → PTm m) (N : PTm n) :
    Syn.subst σ (maximalUnit N) = maximalUnit (Syn.subst σ N) := by
  simp only [maximalUnit,subst_unitRepresentative,Ag,subst_ap2]

theorem order_score_at (i N : PTm n) :
    inst2 orderScore i N = ord (Euler.hv i N) N := by
  simp only [inst2,orderScore,subst_ord,subst_unitRepresentative,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

private theorem score_bound (N i : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (Ag orderScore N N) N ⋏ le (ord (Euler.hv i N) N) (ord (maximalUnit N) N) := by
  have pos := Euler.N_pos hN
  have m := argmax orderScore (x := N) (lt_congr (.eqRefl _) pos hi)
  ipra_rw [pos.eqSymm] at m using [Ag,subst_ap2,subst_inst2]
  rw [order_score_at,order_score_at] at m
  exact m

theorem maximal_unit_spec (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] lt (maximalUnit N) N ⋏ gcd (maximalUnit N) N ≐ one := by
  let j := Ag orderScore N N
  have hj := (score_bound N one hN hN).andE₁
  ipra_cases (eq_or_ne (gcd j N) one) as [unit,bad] with [hj,hN]
  · have e := Euler.hv_of_cop unit
    exact .andI (lt_congr e.eqSymm (.eqRefl _) hj) ((congrGcd e (.eqRefl _)).eqTrans unit)
  · have e := Euler.hv_of_ncop bad
    have cop := Euler.gcd_positive_of_right (a := one) (Euler.N_pos hN)
    exact .andI (lt_congr e.eqSymm (.eqRefl _) hN)
      ((congrGcd e (.eqRefl _)).eqTrans (eq_one_of_dvd_one cop (gcd_dvd_at cop).andE₁))

theorem order_le_maximal (N a : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (ha : Γ ⊢[PRAAx] gcd a N ≐ one) :
    Γ ⊢[PRAAx] le (ord a N) (ord (maximalUnit N) N) := by
  have pos := Euler.N_pos hN
  have cop := Euler.cop_rem hN ha
  have h := (score_bound _ _ hN (Euler.rem_lt hN a)).andE₂
  ipra_rw [Euler.hv_of_cop cop] at h using [subst_ord]
  have ret := (pw_rem_congr pos (Euler.rem_rem hN a).eqSymm _).eqTrans (order_cong cop pos)
  exact le_trans (dvd_le' (Common.succ_pos _) (order_dvd_of_pow ha pos ret) (Common.succ_pos _)) h

theorem order_factor (N a r s : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (ha : Γ ⊢[PRAAx] gcd a N ≐ one) (hr : Γ ⊢[PRAAx] le one r)
    (split : Γ ⊢[PRAAx] ord a N ≐ r * s) :
    Γ ⊢[PRAAx] ord (pw a r) N ≐ s := by
  have pos := Common.pos_of_one_le hr
  have g := gcd_pos (B := ord a N) pos
  have d := gcd_greatest' pos (dvd_self' pos) (dvd_of_eq' pos split)
  have e := le_antisymm (dvd_le' g (gcd_dvd_at g).andE₁ pos) (dvd_le' pos d g)
  have mul := OrderOfPower.ord_pow_mul (Euler.pos_of_cop hN ha) ha (Euler.N_pos hN) pos
  exact Common.mul_cancel_eq pos ((mul_comm _ _).eqTrans
    ((congrMul (.eqRefl _) e.eqSymm).eqTrans (mul.eqTrans split)))

#print axioms subst_ord
#print axioms subst_unitRepresentative
#print axioms subst_maximalUnit
#print axioms order_score_at
#print axioms maximal_unit_spec
#print axioms order_le_maximal
#print axioms order_factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
