import IPRADerivations.Foundations.SignedWeightedSum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogPow2
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Analysis.Polynomials.RootFinding.RealRoots.PolynomialBisection

/-! # Signed sums with harmonic logarithm weights at primes

A pointwise comparison at primes suffices. The prime indicator
annuls the weight at every other index, including zero and one. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul)
open Harmonic (S)
open FactorVector (subst_isP)
open Products (fact)
open Primes (prime)
open Valuation (isP isP_01 prime_of_isP)
open PolynomialBisection (zle_congr zle_scale zle_refl)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace PrimeRemainderHarmonicBound

/-- The numerator of the harmonic logarithm at the mesh `M` and denominator `F`. -/
def logNum (M F N : PTm n) : PTm n := monus (S (M*N) F) (S M F)

theorem subst_logNum {m : ℕ} (σ : Fin n → PTm m) (M F N : PTm n) :
    Syn.subst σ (logNum M F N) = logNum (Syn.subst σ M) (Syn.subst σ F) (Syn.subst σ N) := by
  simp only [logNum, PTm.subst_monus, subst_ap2, PTm.subst_mul]

end PrimeRemainderHarmonicBound

namespace TerminalGainWeight

open PrimeRemainderHarmonicBound (logNum)

def mask : PTm 2 := isP (var 0)
def log (M L i : PTm n) := isP i*logNum M (fact L) i
ipra_subst log [subst_isP,logNum,S]

def reads (w : PTm 2) (M L N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ inst2 w (var 0) (Syn.shift x) ≐ log (Syn.shift M) (Syn.shift L) (var 0))

def column (M L : PTm 1) : PTm 2 := log (scalarAt M (var 1)) (scalarAt L (var 1)) (var 0)

theorem column_reads (M L : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] reads (column M L) (scalarAt M x) (scalarAt L x) N x := by
  unfold reads
  ipra_enter [_hi] using [subst_scalarAt]
  simp only [column,inst2,subst_log,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms column_reads

end TerminalGainWeight

namespace TerminalDeterminantProduct

open TerminalGainWeight (column column_reads)

def primeMajorant (R U : ZB) (N : PTm 1) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (R.val (var 0) (var 1)) (U.val (var 0) (var 1)))

theorem weighted_value (R : ZB) (w : PTm 2) (p y : PTm n) :
    ZT.toZ Γ ((weighted R w).val p y) = ZT.toZ Γ (ZT.ofNat (inst2 w p y)*R.val p y) := by
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,weighted,ZB.toZ_val,inst2_mul,Q.mk_mul,map_mul]
  ring

variable {Δ : List (Fm PTm 1)}

theorem weighted_column_le (R U : ZB) (M L N : PTm 1)
    (h : Δ ⊢[PRAAx] primeMajorant R U N) :
    Δ ⊢[PRAAx] zle ((weighted R (column M L)).sum N (var 0))
      ((weighted U (column M L)).sum N (var 0)) := by
  have logs := column_reads (Γ := Δ) M L N (var 0)
  apply ZB.sum_zle
  ipra_enter [hi]
  have pay := h.allOpen.wk.impE hi
  have weight := logs.allOpen.wk.impE hi
  let i : PTm 2 := var 0
  refine zle_congr (weighted_value _ _ _ _).symm (weighted_value _ _ _ _).symm ?_
  ipra_cases (isP_01 i) as [hz,hp] with [pay,weight]
  · have hw : _ ⊢[PRAAx] inst2 (column M L) (var 0 : PTm 2) (var 1) ≐ zero :=
      weight.eqTrans (mul_eq_zero_of_left hz)
    refine zle_congr ?_ ?_ (zle_refl (ZT.ofNat zero))
    all_goals
      simp only [ZT.toZ_mul,ZT.toZ_ofNat,natEq hw,Q.mk_zero,map_zero]
      ring
  · exact zle_scale _ (pay.impE (prime_of_isP hp))

#print axioms weighted_column_le

end TerminalDeterminantProduct
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
