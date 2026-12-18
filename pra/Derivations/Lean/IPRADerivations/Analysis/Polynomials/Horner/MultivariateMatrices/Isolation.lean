import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Monomial

/-!
# Isolating a variable of an ordered monomial

To move the k-th factor to the right it suffices that this input
commutes with each later input. No commutation among earlier inputs
or with the coefficient is used. The marked coefficient may be
computed with any placeholder at k.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (commutes subst_commutes commute_power flip)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m C E X Y k t i s : PTm n}

def outside (X Y s k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ neg (var 0 ≐ Syn.shift k) ⟶
    entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))
ipra_subst outside [subst_entry,neg,Syn.subst_shift,Syn.shift_subst]

def later (m Y s k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ lt (Syn.shift k) (var 0) ⟶
    commutes (entry (Syn.shift Y) (Syn.shift k)) (entry (Syn.shift Y) (var 0)) (Syn.shift m))
ipra_subst later [subst_commutes,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem outside_at (a : Γ ⊢[PRAAx] outside X Y s k)
    (hi : Γ ⊢[PRAAx] lt i s) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] entry X i ≐ entry Y i := by
  ipra_elim a at i with [hi,ne] using [outside,subst_entry,neg]

private theorem factor_equal (m E : PTm n) (a : Γ ⊢[PRAAx] outside X Y s k)
    (hi : Γ ⊢[PRAAx] lt i s) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] factor m E X i ≐ factor m E Y i := by
  unfold factor
  ipra_rw [outside_at a hi ne] using [RationalCyclicAction.subst_power]

private theorem factor_commutes (E : PTm n) (b : Γ ⊢[PRAAx] later m Y s k)
    (hi : Γ ⊢[PRAAx] lt i s) (l : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] commutes (factor m E Y k) (factor m E Y i) m := by
  ipra_specialize b at i as e with [hi,l] using [later,subst_commutes,subst_entry]
  exact commute_power _ (flip (commute_power _ (flip e)))

private theorem before (m C E : PTm n) (a : Γ ⊢[PRAAx] outside X Y s k) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] monomial m C E Y s k ≐ monomial m C E X k k := by
  suffices aux : ∀ {t}, (Γ ⊢[PRAAx] le t k) →
      (Γ ⊢[PRAAx] monomial m C E Y s t ≐ monomial m C E X k t) from aux (le_refl _)
  intro t ht
  ipra_binduct_upto t using [subst_monomial]
  · exact (monomial_zero _ _ _ _ _).eqTrans (monomial_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [a,hk,ht] using [subst_monomial,subst_outside]
    have l := lt_of_lt_of_le hi ht
    have r := lt_of_lt_of_le l (le_of_lt hk)
    have ne := Common.ne_of_lt l
    ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt r),include_factor _ _ _ _ ne,ih,
      factor_equal _ _ a r ne] using [subst_matMul]

private def isolated (m C E X Y s k t : PTm n) :=
  matEq (monomial m C E Y s t) (matMul (monomial m C E X k t) (factor m E Y k) m m m) m m
ipra_subst isolated [subst_matEq,subst_matMul,subst_monomial,subst_factor]

private theorem advance (a : Γ ⊢[PRAAx] outside X Y s k) (b : Γ ⊢[PRAAx] later m Y s k)
    (hi : Γ ⊢[PRAAx] lt i s)
    (ih : Γ ⊢[PRAAx] lt k i ⟶ isolated m C E X Y s k i)
    (l : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] isolated m C E X Y s k (succ i) := by
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ l) as [past,hit] with [a,b,hi,ih]
  · have ne := Order.ne_symm (Common.ne_of_lt past)
    unfold isolated
    ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt hi),include_factor _ _ _ _ ne,
      factor_equal m E a hi ne] using [subst_matEq,subst_matMul]
    refine matEq_trans (matMul_congr_left _ _ _ _ (ih.impE past))
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_)
    exact matEq_trans (matMul_congr_right _ _ _ _ (factor_commutes E b hi past))
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
  · have h := lt_congr hit.eqSymm (.eqRefl _) hi
    ipra_rw [hit.eqSymm] using [subst_isolated]
    unfold isolated
    ipra_rw [include_factor _ _ _ _ (Common.ne_of_lt h),omit_factor,before _ _ _ a h] using
      [subst_matEq,subst_matMul]
    exact matEq_refl _ _ _

theorem isolate (C E : PTm n) (a : Γ ⊢[PRAAx] outside X Y s k)
    (b : Γ ⊢[PRAAx] later m Y s k) (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] matEq (monomial m C E Y s s)
      (matMul (monomial m C E X k s) (factor m E Y k) m m m) m m := by
  suffices aux : ∀ {t}, (Γ ⊢[PRAAx] le t s) → (Γ ⊢[PRAAx] lt k t ⟶ isolated m C E X Y s k t) from
    (aux (le_refl _)).impE hk
  intro t ht
  ipra_binduct_upto t using [subst_isolated]
  · exact .impI (le_lt_absurd _ (zero_le _) Prf.hyp0)
  · ipra_step [ih,hi] with [a,b,ht] using [subst_isolated,subst_outside,subst_later]
    exact .impI (advance a.wk b.wk (lt_of_lt_of_le hi ht).wk ih.wk Prf.hyp0)

#print axioms outside_at
#print axioms isolate

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
