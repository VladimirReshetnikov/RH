import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithRankSearch

/-! Compact the least Smith ranks to a consecutive list of isometry
classes at one prime. Every allowed rank has an explicit index and
two inverse integral maps to and from its representative. -/

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank sel eqK equalizer_incl equalizer_unique equalizer_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k l i j : PTm n}

def firstTest : PTm 2 :=
  Search.mu rankTest (succ (fstT (var 1))) (pairT (var 0) (sndT (var 1)))

def classData (s e p : PTm n) := pairT (halfRank s e) (fixedData s e p)

def classCount (s e p : PTm n) :=
  rank (eqK firstTest (var 0)) (succ (halfRank s e)) (classData s e p)

def classRank (s e p i : PTm n) :=
  sel (eqK firstTest (var 0)) i (succ (halfRank s e)) (classData s e p)

def classIndex (s e p k : PTm n) :=
  rank (eqK firstTest (var 0)) (firstRank s e p k) (classData s e p)

theorem first_test (s e p k : PTm n) :
    Γ ⊢[PRAAx] inst2 firstTest k (classData s e p) ≐ firstRank s e p k := by
  have t (W x : PTm n) : Γ ⊢[PRAAx] inst2 firstTest k (pairT W x) ≐
      Search.mu rankTest (succ W) (pairT k x) := by
    ipra_eval [firstTest,Search.mu]
  exact t _ _

theorem class_kept (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (classCount s e p)) :
    let r := classRank s e p i
    Γ ⊢[PRAAx] le r (halfRank s e) ⋏ firstRank s e p r ≐ r := by
  have a := equalizer_incl firstTest (var 0) h
  have g := a.andE₂
  simp only [inst2,Syn.subst_var,Matrix.cons_val_zero] at g
  exact .andI (Common.le_of_lt_succ a.andE₁) ((first_test s e p (classRank s e p i)).eqSymm.eqTrans g)

theorem change_rank (s e p l : PTm n) (d : Γ ⊢[PRAAx] i ≐ j)
    (h : Γ ⊢[PRAAx] related s e p j p l) : Γ ⊢[PRAAx] related s e p i p l :=
  (rank_test s e p i l).eqSymm.eqTrans ((congrInst2 rankTest d (.eqRefl _)).eqTrans
    ((rank_test s e p j l).eqTrans h))

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem first_invariant (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (hl : Γ ⊢[PRAAx] le l (halfRank s e)) (a : Γ ⊢[PRAAx] related s e p k p l) :
    Γ ⊢[PRAAx] firstRank s e p k ≐ firstRank s e p l := by
  have x := least_rank s e hk (related_self s e hp hk)
  have y := least_rank s e hl (related_self s e hp hl)
  have r := related_trans s e hp x.andE₁ hp hk hp hl x.andE₂.andE₁ a
  have t := related_trans s e hp y.andE₁ hp hl hp hk y.andE₂.andE₁
    (related_symm s e hp hk hp hl a)
  exact le_antisymm (least_rank s e y.andE₁ t).andE₂.andE₂
    (least_rank s e x.andE₁ r).andE₂.andE₂

theorem class_complete (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let i := classIndex s e p k
    Γ ⊢[PRAAx] lt i (classCount s e p) ⋏ related s e p (classRank s e p i) p k := by
  have a := least_rank s e hk (related_self s e hp hk)
  have r := first_invariant s e hp a.andE₁ hk a.andE₂.andE₁
  have t : Γ ⊢[PRAAx] inst2 firstTest (firstRank s e p k) (classData s e p) ≐
      inst2 (var 0) (firstRank s e p k) (classData s e p) := by
    simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using
      (first_test s e p (firstRank s e p k)).eqTrans r
  have w := equalizer_factor firstTest (var 0) (Common.succ_le_succ a.andE₁) t
  exact .andI w.andE₁ (change_rank s e p k w.andE₂ a.andE₂.andE₁)

theorem class_unique (h : Γ ⊢[PRAAx] lt i (classCount s e p))
    (g : Γ ⊢[PRAAx] lt j (classCount s e p))
    (a : Γ ⊢[PRAAx] related s e p (classRank s e p i) p (classRank s e p j)) :
    Γ ⊢[PRAAx] i ≐ j := by
  have x := class_kept s e h
  have y := class_kept s e g
  have r := x.andE₂.eqSymm.eqTrans ((first_invariant s e hp x.andE₁ y.andE₁ a).eqTrans y.andE₂)
  exact (equalizer_unique firstTest (var 0) h r).eqTrans
    (equalizer_unique firstTest (var 0) g (.eqRefl _)).eqSymm

#print axioms first_test
#print axioms class_kept
#print axioms change_rank
#print axioms first_invariant
#print axioms class_complete
#print axioms class_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
