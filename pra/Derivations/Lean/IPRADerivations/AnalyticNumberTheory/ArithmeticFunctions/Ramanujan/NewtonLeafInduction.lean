import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonLeafExtension
import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Positivity from the signed monomial tests

Fix the final degree e throughout the induction. At degree k the
probe bound allows e − k further products. A successor step uses
one of those products. At k = e the bound is the original probe. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (cap subst_cap cap_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e m A : PTm n}

theorem through_range (k A : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] le k e ⟶ through N k (cap N (bound N e) A (monus e k)) := by
  ipra_binduct k using [subst_through,subst_cap,subst_bound,PTm.subst_monus]
  · exact .impI (through_zero _ _)
  · ipra_step [ih] with [hn] using [subst_through,subst_cap,subst_bound,PTm.subst_monus]
    ipra_enter [hk] with [hn,ih]
    have prev := ih.impE (le_of_lt hk)
    ipra_rw [Common.monus_succ_of_lt hk] at prev using [subst_through,subst_cap]
    exact through_succ hn hk prev

theorem positive_of_leaves (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] leaves N m A) :
    Γ ⊢[PRAAx] test N A (projected N m) := by
  have full := (through_range (e := m) m A hn).impE (le_refl m)
  ipra_rw [monus_self m,cap_zero N (bound N m) A] at full using [subst_through,subst_cap]
  exact through_at full hm (le_refl m) (le_refl A) h

#print axioms through_range
#print axioms positive_of_leaves

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
