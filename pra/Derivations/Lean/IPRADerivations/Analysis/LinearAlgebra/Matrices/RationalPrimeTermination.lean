import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeTransition
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # Termination of the prime-dimensional reduction

After i steps the current polynomial already gives a nonzero stable
power or is linear, or the remaining measure plus i is still bounded
by the initial allowance. One more step than that allowance suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 38500

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeQuotientDescent (fuel subst_fuel)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockAlgebraDeterminant
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalQuotientRemoval (singularMonic)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K C m h d st i : PTm n}

private def body : PTm 3 :=
  let x := sndT (var 2)
  step (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 1)

def run (K m h st i : PTm n) :=
  ap2 (rec2 (fstT (var 0)) body) i (pairT st (pairT K (pairT m h)))

def result (K C m h d : PTm n) :=
  run K m h (pack d C (identityMat (m*h))) (succ (fuel m m m))

def budget (E a K m h st i : PTm n) :=
  valid E a K m h st ⋏ (finished K m h st ⋎ le (i + measure m h st) (fuel m m m))

ipra_subst run [subst_ap2,subst_pairT]
ipra_subst result [subst_run,subst_pack,subst_identityMat,subst_fuel]
ipra_subst budget [subst_valid,subst_finished,subst_measure,subst_fuel]

theorem run_zero (K m h st : PTm n) :
    Γ ⊢[PRAAx] run K m h st zero ≐ st := by
  refine (rec2_zero (fstT (var 0)) body (pairT st (pairT K (pairT m h)))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem run_succ (K m h st i : PTm n) :
    Γ ⊢[PRAAx] run K m h st (succ i) ≐ step K m h (run K m h st i) := by
  refine (rec2_succ (fstT (var 0)) body i (pairT st (pairT K (pairT m h)))).eqTrans ?_
  ipra_eval! [body,run,subst_step]

theorem budget_step (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ih : Γ ⊢[PRAAx] budget E a K m h st i) :
    Γ ⊢[PRAAx] budget E a K m h (step K m h st) (succ i) := by
  have tr := transition hh field hp hk ih.andE₁
  refine .andI tr.andE₁ ?_
  ipra_rcases tr.andE₂ as done | fall with [ih]
  · exact .orI₁ done
  refine .orI₂ (.orE ih.andE₂ (.botE _ (fall.andE₁.wk.impE Prf.hyp0)) ?_)
  exact le_trans (le_congr ((add_succ i _).eqTrans (succ_add i _).eqSymm) (.eqRefl _)
    (add_le_add_left i fall.andE₂.wk)) Prf.hyp0

theorem run_budget (i : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (field : Γ ⊢[PRAAx] isRatField E a h) (hp : Γ ⊢[PRAAx] prime m)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ok : Γ ⊢[PRAAx] valid E a K m h st) :
    Γ ⊢[PRAAx] budget E a K m h (run K m h st i) i := by
  ipra_binduct i using [subst_budget,subst_run]
  · ipra_rw [run_zero] using [subst_budget]
    exact .andI ok (.orI₂ (le_congr (zero_add _).eqSymm (.eqRefl _) (measure_bound hh field ok)))
  · ipra_step [ih] with [hh,field,hp,hk] using
      [subst_budget,subst_run,subst_isRatField,subst_prime,subst_isBlockAlgMat]
    ipra_rw [run_succ] using [subst_budget]
    exact budget_step hh field hp hk ih

theorem result_spec (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (pos : Γ ⊢[PRAAx] le one d) (small : Γ ⊢[PRAAx] lt d m)
    (hc : Γ ⊢[PRAAx] singularMonic E a K C m h d) :
    let t := result K C m h d
    Γ ⊢[PRAAx] valid E a K m h t ⋏ finished K m h t := by
  intro t
  let F := fuel m m m
  have out := run_budget (succ F) hh field hp hk (start hh field pos small hc)
  exact .andI out.andE₁ (.orE out.andE₂ Prf.hyp0
    (not_succ_le_self F _ (le_trans (le_add_right (succ F) (measure m h t)) Prf.hyp0)))

#print axioms run_zero
#print axioms run_succ
#print axioms budget_step
#print axioms run_budget
#print axioms result_spec

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
