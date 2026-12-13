import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSum

/-! Evaluate a residue vector sum against a Gaussian sum at arbitrary precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalFiniteSum (sum)
open HeckeColengthResidueSums (weightedVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_weighted (w f g : PTm 2) (p k F z N x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k)
        (visibleNat (inst2 w (var 0) (Syn.shift x) *
          value (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift z)))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (value F (weightedVector w f (pw p k) F N x) z))
      (sum g N y) := by
  have read := value_weighted w f _ F N x z (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
  refine q_agree_trans hp (visible_of_rem _ _ _ _ hp read) ?_
  refine q_agree_congr (visible_sum _ _ _).eqSymm (.eqRefl _) (q_agree_sum _ _ _ _ _ _ _ hp ?_)
  ipra_enter [hi] using [subst_pairT]
  rw [visible_body_at]
  exact q_agree_congr (visible_congr (term_at _ _ _ _ _ _).eqSymm) (.eqRefl _)
    (h.allOpen.wk.impE hi)

#print axioms sample_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
