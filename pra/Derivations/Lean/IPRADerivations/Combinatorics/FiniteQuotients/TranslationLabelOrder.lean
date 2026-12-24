import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelCoding

/-! # A common multiple for transitive quotient labels

For each ordered pair of labels it suffices to have a row sending
the entire first fiber into the second. The choice may depend on
both labels. The computed order depends only on the table. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open UniformFiberCardinality (hasInjection allTargets allPairs subst_hasInjection
  subst_allTargets hasInjection_of_injects dvd_of_injections)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (f : PTm 2)
variable {N R x y i j : PTm n}

def reaches (N x y i j : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏
    sends T f (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0) (Syn.shift i) (Syn.shift j))

def reachesAll (N R x y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    reaches T f (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0))

def transitive (N R x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    reachesAll T f (Syn.shift N) (Syn.shift R) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst reaches [Fm.subst_ex,subst_sends]
ipra_subst reachesAll [subst_reaches]
ipra_subst transitive [subst_reachesAll]

theorem transitive_at (h : Γ ⊢[PRAAx] transitive T f N R x y)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] reaches T f N x y i j := by
  ipra_elim h at i with [hi] using [transitive,subst_reachesAll]
    at j with [hj] using [reachesAll,subst_reaches]

theorem injection_of_reaches (hN : Γ ⊢[PRAAx] le one N)
    (comp : Γ ⊢[PRAAx] compatible T f N x y) (fine : Γ ⊢[PRAAx] refines T f N x y)
    (h : Γ ⊢[PRAAx] reaches T f N x y i j) :
    Γ ⊢[PRAAx] hasInjection (classLabel T f) (classMove T)
      (order T N x) (fiberData N x y) i j := by
  unfold reaches at h
  ipra_obtain ⟨ha,send⟩ := h with [hN,comp,fine] using
    [subst_compatible,subst_refines,subst_hasInjection,subst_order,subst_fiberData,subst_sends]
  exact hasInjection_of_injects (row_injects T f hN ha (compatible_bound T f comp ha) fine send)

theorem injections_of_transitive (hN : Γ ⊢[PRAAx] le one N)
    (comp : Γ ⊢[PRAAx] compatible T f N x y) (fine : Γ ⊢[PRAAx] refines T f N x y)
    (trans : Γ ⊢[PRAAx] transitive T f N R x y) :
    Γ ⊢[PRAAx] allPairs (classLabel T f) (classMove T)
      (order T N x) R (fiberData N x y) := by
  unfold allPairs
  ipra_enter [hi] with [hN,comp,fine,trans] using
    [subst_compatible,subst_refines,subst_transitive,subst_allTargets,subst_order,subst_fiberData]
  unfold allTargets
  ipra_enter [hj] with [hN,comp,fine,trans,hi] using
    [subst_compatible,subst_refines,subst_transitive,subst_hasInjection,subst_order,subst_fiberData]
  exact injection_of_reaches T f hN comp fine (transitive_at T f trans hi hj)

theorem dvd_order_of_le (hN : Γ ⊢[PRAAx] le one N) (hR : Γ ⊢[PRAAx] le R N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (comp : Γ ⊢[PRAAx] compatible T f N x y)
    (trans : Γ ⊢[PRAAx] transitive T f N R x y) :
    Γ ⊢[PRAAx] dvd R (order T N x) :=
  dvd_of_injections _ _ _ _ _ (classLabel_bound T N x hf)
    (injections_of_transitive T f hN comp (refines_of_compatible T f hN hR hf comp) trans)

#print axioms transitive_at
#print axioms injection_of_reaches
#print axioms injections_of_transitive
#print axioms dvd_order_of_le

end LeanProofs.IPRA.Combinatorics.TranslationLabels
