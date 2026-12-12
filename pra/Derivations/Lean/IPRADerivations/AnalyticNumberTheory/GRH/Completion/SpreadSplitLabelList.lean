import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitLabelMonic

/-! List excluded labels of degree r+1. Each block
has p^r slots. Block zero records the factor X, the next
blocks use the roots of unity, and the last r+1 blocks
are indexed by the degree of a repeated factor. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linear (p r a b : PTm n) :=
  pmul p (succ (succ r)) (linW p a) (fullWord p r b)

def repeated (p r e d a b : PTm n) :=
  let A := fullWord p e a
  let m := succ (succ r)
  pmul p m (pmul p m A A) (fullWord p d b)

def square (p r e v : PTm n) :=
  let d := monus (succ r) (e+e)
  let B := pw p (succ r)
  let a := rem v (pw p e)
  let b := rem (quo v (pw p e)) (pw p d)
  choose (e+e) (succ r) (strip B (repeated p r e d a b)) B

def factor (p M i : PTm n) :=
  choose i zero zero (constant p M (pred i))

def slot (p r M i v : PTm n) :=
  let L := length p M
  choose i L (strip (pw p (succ r)) (linear p r (factor p M i) v))
    (square p r (monus i L) v)

def entry (p r M j : PTm n) := slot p r M (quo j (pw p r)) (rem j (pw p r))

def products : PTm 2 :=
  let z := var 1
  entry (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def capacity (p r M : PTm n) := (one+length p M+succ r)*pw p r

def data (p r M : PTm n) := pairT (capacity p r M) (pairT p (pairT r M))

def amount (p r M : PTm n) :=
  size (opposite (listed products)) (pw p (succ r)) (data p r M)

def allowed (p r M w : PTm n) :=
  inst2 (listed products) w (data p r M) ≐ zero

theorem subst_linear {m : ℕ} (σ : Fin n → PTm m) (p r a b : PTm n) :
    Syn.subst σ (linear p r a b) =
      linear (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [linear,subst_pmul,linW,subst_fullWord,PTm.subst_succ,PTm.subst_zero]

theorem subst_repeated {m : ℕ} (σ : Fin n → PTm m) (p r e d a b : PTm n) :
    Syn.subst σ (repeated p r e d a b) =
      repeated (Syn.subst σ p) (Syn.subst σ r) (Syn.subst σ e) (Syn.subst σ d)
        (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [repeated,subst_pmul,subst_fullWord,PTm.subst_succ]

ipra_subst square [subst_repeated,quo,rem,subst_ap2]
ipra_subst factor
ipra_subst slot [subst_linear]
ipra_subst entry [quo,rem,subst_ap2]
ipra_subst capacity
ipra_subst data
ipra_subst amount
ipra_subst allowed

theorem product_at (p r M j : PTm n) :
    Γ ⊢[PRAAx] inst2 products j (pairT p (pairT r M)) ≐ entry p r M j := by
  ipra_eval [products,subst_entry]

theorem packed (p r M i v : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt v (pw p r)) :
    Γ ⊢[PRAAx] entry p r M (i*pw p r+v) ≐ slot p r M i v := by
  have q := BlockSum.qr_block (i := i) (Common.pos_of_one_le (pw_one_le hp r)) hv
  unfold entry
  ipra_rw [q.andE₁,q.andE₂] using [subst_slot]

#print axioms product_at
#print axioms packed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
