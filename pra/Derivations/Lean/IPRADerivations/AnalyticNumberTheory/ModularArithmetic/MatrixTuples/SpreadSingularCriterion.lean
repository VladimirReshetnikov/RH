import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPrime

/-! The finite test recognizes exactly the tuples with
trivial kernels at a prime. A vector is a word of length
N in radix p, so the zero vector has code zero. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def primeAt (p : PTm n) := Primes.prime p

ipra_subst primeAt [Primes.prime,Syn.subst_shift,Syn.shift_subst,neg]

def regularAt (p N w l : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift N)) ⟶
    vanishes (Syn.shift p) (Syn.shift N) (Syn.shift w) (Syn.shift l) (var 0) ≐ one ⟶
    var 0 ≐ zero)

def regular (p N s w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    regularAt (Syn.shift p) (Syn.shift N) (Syn.shift w) (var 0))

ipra_subst regularAt [Syn.subst_shift,Syn.shift_subst]
ipra_subst regular [Syn.subst_shift,Syn.shift_subst]

theorem no_kernel (p N s t w l u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (pass : Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ zero)
    (hl : Γ ⊢[PRAAx] lt l s) (hu : Γ ⊢[PRAAx] lt u (pw p N))
    (h : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] u ≐ zero := by
  change Γ ⊢[PRAAx] primeAt p at prime
  have hall : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift u) (var 0) ≐ digit (Syn.shift p) zero (var 0)) := by
    ipra_enter [hj] with [hp,prime,pass,hl,h] using [subst_vanishes,subst_args,subst_digit,subst_primeAt]
    ipra_scope j sh Δ shifting [p,u,t]
    ipra_cases (eq_or_ne (digit p' u' j) zero) as [z,nz] with [hp,prime,pass,hl,h,hj]
    · exact z.eqTrans (coef_zero_word (le_trans Common.one_le_two hp) j).eqSymm
    · have bad := reject_nonzero _ _ _ t' _ _ _ _ hp prime hl hj nz h
      exact one_ne_zero _ (bad.eqSymm.eqTrans pass)
  have pos := le_trans Common.one_le_two hp
  refine word_ext pos hu (zero_lt_pw pos N) ?_
  rw [shf_zero]
  exact hall.allOpen.wk.impE .hyp0

theorem zero_of_regular (p N s t w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regular p N s w) :
    Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ zero := by
  ipra_cases (eq_or_ne (inst2 rejects w (args p N s t)) zero) as [ok,bad] with [hp,a]
  · exact ok
  · let l := badPlace p N s w
    let u := badVector p N w l
    have b := locate _ _ _ _ _ bad
    have c := candidate_read _ _ _ _ _ b.andE₂.andE₂
    let Δ := neg (inst2 rejects w (args p N s t) ≐ zero) :: Γ
    have reg : Δ ⊢[PRAAx] regularAt p N w l := by
      have hl := b.andE₁
      ipra_elim a at l with [hl] using [regular,subst_regularAt]
    have e : Δ ⊢[PRAAx] u ≐ zero := by
      have hu := b.andE₂.andE₁
      have hv := c.andE₂.andE₂
      ipra_elim reg at u with [hu,hv] using [regularAt,subst_vanishes]
    have z : Δ ⊢[PRAAx] digit p u (pivot p N u) ≐ zero := by
      ipra_rw [e] using [subst_digit,subst_pivot]
      exact coef_zero_word (le_trans Common.one_le_two hp) _
    exact one_ne_zero _ (c.andE₂.andE₁.eqSymm.eqTrans z)

theorem criterion (p N s t w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (prime : Γ ⊢[PRAAx] Primes.prime p) :
    let ok := inst2 rejects w (args p N s t) ≐ zero
    Γ ⊢[PRAAx] (ok ⟶ regular p N s w) ⋏ (regular p N s w ⟶ ok) := by
  intro ok
  refine .andI (.impI ?_) (.impI (zero_of_regular _ _ _ _ _ hp.wk .hyp0))
  have pass : ok :: Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ zero := .hyp0
  have p0 := hp.wk (ψ := ok)
  have pr := prime.wk (ψ := ok)
  change ok :: Γ ⊢[PRAAx] primeAt p at pr
  unfold regular regularAt
  ipra_enter [hl,hu,h] with [p0,pr,pass] using [subst_primeAt,subst_args,subst_vanishes]
  exact no_kernel _ _ _ _ _ _ _ p0 pr pass hl hu h

#print axioms no_kernel
#print axioms zero_of_regular
#print axioms criterion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
