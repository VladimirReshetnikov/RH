import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartUnique

/-! Compare the valuation of one convolution term with all the others.
Only nonzero terms need a comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPrimeValuation (value_multiply)
open TerminalIndexedFactors (factors)

def piece (a b : PTm 2) : PTm 2 :=
  let t := fstT (var 1)
  let x := sndT (var 1)
  RationalArithmetic.multiply (inst2 a (var 0) x) (inst2 b (t+var 0) x)

theorem piece_at (a b : PTm 2) (x t j : PTm n) :
    Γ ⊢[PRAAx] inst2 (piece a b) j (pairT t x) ≐
      RationalArithmetic.multiply (inst2 a j x) (inst2 b (t+j) x) := by
  ipra_eval [piece]
  change Γ ⊢[PRAAx] RationalArithmetic.multiply (inst2 a j (sndT (pairT t x))) (inst2 b (fstT (pairT t x)+j) (sndT (pairT t x))) ≐ _
  ipra_rw [fst_pair t x,snd_pair t x]

def least (a : PTm 2) (p m r x N j : PTm n) :=
  Fm.all (le (var 0) (Syn.shift N) ⟶ nonzero (inst2 a (var 0) (Syn.shift x)) ⟶
    zle (tilt (Syn.shift m) (Syn.shift r) (Syn.shift j)
      (RationalPrimeValuation.value (Syn.shift p) (inst2 a (Syn.shift j) (Syn.shift x))))
      (tilt (Syn.shift m) (Syn.shift r) (var 0) (RationalPrimeValuation.value (Syn.shift p) (inst2 a (var 0) (Syn.shift x)))))

ipra_subst least [subst_zle,subst_tilt,subst_nonzero,RationalPrimeValuation.subst_value,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem least_at {a : PTm 2} {p m r x N j k : PTm n} (h : Γ ⊢[PRAAx] least a p m r x N j)
    (hk : Γ ⊢[PRAAx] le k N) (hn : Γ ⊢[PRAAx] nonzero (inst2 a k x)) :
    Γ ⊢[PRAAx] zle (tilt m r j (RationalPrimeValuation.value p (inst2 a j x))) (tilt m r k (RationalPrimeValuation.value p (inst2 a k x))) := by
  ipra_elim h at k with [hk,hn] using [least,subst_zle,subst_tilt,subst_nonzero,RationalPrimeValuation.subst_value,subst_inst2]

theorem least_pick (a : PTm 2) (p m r e x N : PTm n) :
    Γ ⊢[PRAAx] least a p m r x N (pick a p m r e x N) := by
  unfold least
  ipra_enter [hk,hn] using [subst_zle,subst_tilt,subst_nonzero,RationalPrimeValuation.subst_value,subst_inst2,subst_pick]
  exact pick_min _ _ _ _ _ _ _ _ hk hn

private theorem plus_one {A B : ZT n} (h : Γ ⊢[PRAAx] ZT.eq A B) :
    ZT.toZ Γ (B+ZT.ofNat one) = ZT.toZ Γ (A+ZT.ofNat one) := by
  rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_eq h]

theorem least_sole (a b : PTm 2) (p m x N t j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] le j m) (ht : Γ ⊢[PRAAx] le (t+m) N)
    (ha : Γ ⊢[PRAAx] nonzero (inst2 a j x)) (hb : Γ ⊢[PRAAx] nonzero (inst2 b (t+j) x))
    (la : Γ ⊢[PRAAx] least a p m zero x m j)
    (lb : Γ ⊢[PRAAx] least b p m two x N (t+j)) :
    Γ ⊢[PRAAx] sole (piece a b) p j (succ m) (pairT t x) := by
  unfold sole
  ipra_enter [hk,hne] with [hp,hj,ht,ha,hb,la,lb] using [Fermat.subst_prime,subst_nonzero,
    subst_inst2,subst_least,subst_higher]
  ipra_scope k sh Δ shifting [p,m,x,N,t,j]
  ipra_rw [piece_at a b x' t' j',piece_at a b x' t' k]
  unfold higher
  ipra_enter [hn] with [hp,hj,ht,ha,hb,la,lb,hk,hne]
  have z := factors _ _ hn
  have small := Common.le_of_lt_succ hk
  have u := dominates m' j' k t' _ _ _ _ hj small hne (least_at la small z.andE₁)
    (least_at lb (le_trans (add_le_add_left _ small) ht) z.andE₂)
  have v := value_multiply _ _ _ hp ha hb
  have w := value_multiply _ _ _ hp z.andE₁ z.andE₂
  refine PolynomialBisection.zle_congr ?_ (ZT.toZ_eq w.andE₂).symm u
  exact plus_one v.andE₂

#print axioms least_pick
#print axioms least_sole

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
