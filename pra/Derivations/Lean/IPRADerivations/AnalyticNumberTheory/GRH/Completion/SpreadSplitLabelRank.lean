import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTupleBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelTotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameLevel
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.TupleWeights

/-! Use the actual allowed list and good tuple count
in the discarded rank criterion. The remaining primitive
polynomial input is the bound from counting roots of
minimal polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi)
open PrimeFactors (block primitive_rate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def accept := opposite (listed products)

def goodCount (T : PTm 2) (p r M s y : PTm n) :=
  Tuples.good accept T s (Tuples.params (pw p (succ r)) (data p r M) y)

ipra_subst goodCount

theorem coverage (T : PTm 2) (p r M s y : PTm n) :
    Γ ⊢[PRAAx] le (pw (amount p r M) s)
      (goodCount T p r M s y + pw (size (opposite T) (pw p (succ r)) y) s) := by
  have h := Tuples.cover (Γ := Γ) accept T s (Tuples.params (pw p (succ r)) (data p r M) y)
  have a : Γ ⊢[PRAAx] Tuples.base accept (Tuples.params (pw p (succ r)) (data p r M) y) ≐
      amount p r M := by
    unfold Tuples.base Tuples.params amount accept
    ipra_pair_simp using [subst_size]
  have b : Γ ⊢[PRAAx] Tuples.other T (Tuples.params (pw p (succ r)) (data p r M) y) ≐
      size (opposite T) (pw p (succ r)) y := by
    unfold Tuples.other Tuples.params
    ipra_pair_simp using [subst_size]
  ipra_rw [a,b] at h
  exact h

private theorem complement (B C A t : PTm n) (e : Γ ⊢[PRAAx] C+A ≐ B)
    (h : Γ ⊢[PRAAx] le B (t*A)) :
    Γ ⊢[PRAAx] le C B ⋏ le (t*C+B) (t*B) := by
  refine .andI (le_congr (.eqRefl _) e (le_add_right _ _)) ?_
  ipra_le sl h with 𝔞 t*natEq e.eqSymm

theorem rank_bound (T : PTm 2) (p r M s y G R K u : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hn : Γ ⊢[PRAAx] le (succ r) p)
    (hm : Γ ⊢[PRAAx] le one M) :
    let N := succ r
    let B := pw p N
    let D := p*B
    let j := goodCount T p r M s y
    (Γ ⊢[PRAAx] le (phi (monus B one)) (N*size T B y)) →
    (Γ ⊢[PRAAx] le (R*pw D s+G*(j*pw (monus p N) s)) (G*pw D s)) →
    (Γ ⊢[PRAAx] le (K*K*s*(one+M+two*N)) p) →
    (Γ ⊢[PRAAx] le (K*K) (pw two u)) →
    (Γ ⊢[PRAAx] le (block p N*u) s) →
    (Γ ⊢[PRAAx] le (K*K*R) (G*two)) := by
  intro N B D j prim mass level scale places
  have gap := primitive_rate p N (size T B y) hp.andE₁ (Common.one_le_succ r) prim
  have b := complement _ _ _ _ (partition T B y) gap
  have ht : Γ ⊢[PRAAx] le one (block p N) := by ipra_pos using [block,N]
  exact Analysis.TupleCoverage.labels_bound p N M (amount p r M) (size (opposite T) B y) j G R K _ u s
    (le_trans Common.one_le_two hp.andE₁) hn ht (count _ _ _ hp hm).andE₁ b.andE₁
    (weighted p r M hp hm) b.andE₂ (coverage _ _ _ _ _ _) mass level scale places

#print axioms coverage
#print axioms rank_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
