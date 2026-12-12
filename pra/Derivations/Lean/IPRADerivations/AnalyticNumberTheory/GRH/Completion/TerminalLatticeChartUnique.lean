import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartIsolate

/-! A finite sum equal to zero has no unique least valuation. We
apply the weighted isolation lemma one digit above that least value. -/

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

open TerminalIndexedCharge (weight subst_weight)
open TerminalIndexedValuation (scaled pays)
open TerminalWeightedLocal (weighted)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)

def higher (p z y : PTm n) := nonzero y ⟶ zle (RationalPrimeValuation.value p z + ZT.ofNat one) (RationalPrimeValuation.value p y)
def sole (a : PTm 2) (p j N x : PTm n) := Fm.all
  (lt (var 0) (Syn.shift N) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
    higher (Syn.shift p) (inst2 a (Syn.shift j) (Syn.shift x)) (inst2 a (var 0) (Syn.shift x)))

ipra_subst higher [subst_nonzero,subst_zle,RationalPrimeValuation.subst_value]
ipra_subst sole [subst_higher,subst_inst2,Syn.subst_shift,Syn.shift_subst]

def barrier (p z : PTm n) :=
  let u := -(RationalPrimeValuation.value p z + ZT.ofNat one)
  weight p u.pos u.neg one

ipra_subst barrier [subst_weight,RationalPrimeValuation.subst_value]

theorem barrier_iff (p z y : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.iff (higher p z y) (weighted p (barrier p z) y) := by
  let u := -(RationalPrimeValuation.value p z + ZT.ofNat one)
  have a := TerminalIndexedValuation.scaled p y u.pos u.neg one hp
  refine .andI ?_ ?_
  · ipra_enter [h] with [a]
    refine a.iffMp ?_
    unfold pays
    ipra_enter [hy] with [h]
    change _ ⊢[PRAAx] zle (ZT.ofNat zero) (RationalPrimeValuation.value p y + ZT.ofNat one * (-(RationalPrimeValuation.value p z + ZT.ofNat one)))
    ipra_zle zsl (h.impE hy)
  · ipra_enter [h] with [a]
    have b := a.iffMpr h
    unfold higher
    ipra_enter [hy] with [b]
    have t := b.impE hy
    change _ ⊢[PRAAx] zle (ZT.ofNat zero) (RationalPrimeValuation.value p y + ZT.ofNat one * (-(RationalPrimeValuation.value p z + ZT.ofNat one))) at t
    ipra_zle zsl t

theorem impossible (a : PTm 2) (p j N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] sum a N x ≐ scalarZero)
    (hn : Γ ⊢[PRAAx] nonzero (inst2 a j x)) (s : Γ ⊢[PRAAx] sole a p j N x) :
    Γ ⊢[PRAAx] Fm.bot := by
  let z := inst2 a j x
  let c := barrier p z
  have all : Γ ⊢[PRAAx] exceptAt a p c j N x := by
    unfold exceptAt c z
    ipra_enter [hi,hne] with [hp,s] using [Fermat.subst_prime,subst_sole,subst_barrier,subst_inst2]
    refine (barrier_iff _ _ _ hp).iffMp ?_
    ipra_elim s at (var 0) with [hi,hne] using [sole,subst_higher,subst_inst2]
  have v := (isolate _ _ _ _ _ _ hp all).impE hj
  have e := v.impE (TerminalWeightedLocal.congr _ (.eqRefl _) h (TerminalWeightedLocal.empty p c hp))
  have b := ((barrier_iff p z z hp).iffMpr e).impE hn
  have w : Γ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) := by ipra_zle zsl b
  exact lt_zero_absurd _ (le_congr (add_zero _) (zero_add _) w)

#print axioms barrier_iff
#print axioms impossible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
