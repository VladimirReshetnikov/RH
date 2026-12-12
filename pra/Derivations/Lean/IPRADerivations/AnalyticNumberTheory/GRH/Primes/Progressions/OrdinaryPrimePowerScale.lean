import IPRADerivations.Core.EvalTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimeBands
import IPRADerivations.Core.Pigeonhole

/-! Compute the integer part of log_q(p^i) by bounded search.
Only order and natural powers are used. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold : PTm 2 :=
  monus (succ (sndT (var 1))) (pw (fstT (var 1)) (succ (var 0)))

def exponent (p q i : PTm n) := Search.mu threshold (succ i) (pairT q (pw p i))

ipra_subst exponent [Search.mu]

theorem threshold_at (q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 threshold i (pairT q x) ≐ monus (succ x) (pw q (succ i)) := by
  ipra_eval [threshold]

theorem exponent_bounds (p q i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] le p q) :
    let j := exponent p q i
    Γ ⊢[PRAAx] le j i ⋏ le (pw q j) (pw p i) ⋏ lt (pw p i) (pw q j*q) := by
  intro j
  have last : Γ ⊢[PRAAx] lt (pw p i) (pw q (succ i)) := by
    ipra_rw [pw_succ]
    have a := pw_one_le (le_trans hp h) i
    have b := pw_le_pw i h
    ipra_le sl b + sl a + 𝔞 (pw q i)*sl hq
  have found := Search.search_found ((threshold_at _ _ _).eqTrans last) (Order.lt_succ_of_le (le_refl i))
  refine .andI found.andE₂.andE₂ (.andI ?_ ?_)
  · ipra_cases (lt_or_le zero j) as [pos,z] with [hp]
    · have e := Common.pos_of_one_le pos
      have m := Search.search_minimal (f := threshold) (N := succ i) (x := pairT q (pw p i))
        (show _ ⊢[PRAAx] lt (pred j) j from le_congr (.eqRefl _) e.eqSymm (le_refl _))
      ipra_cases (lt_or_le (pw p i) (pw q j)) as [bad,good] with [e,m]
      · ipra_rw [e] at bad
        exact .botE _ (m.impE ((threshold_at _ _ _).eqTrans bad))
      · exact good
    · have e := le_antisymm z (zero_le _)
      ipra_rw [e,pw_zero]
      exact pw_one_le hp _
  · ipra_rw [← pw_succ]
    exact (threshold_at _ _ _).eqSymm.eqTrans found.andE₂.andE₁

#print axioms threshold_at
#print axioms exponent_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
