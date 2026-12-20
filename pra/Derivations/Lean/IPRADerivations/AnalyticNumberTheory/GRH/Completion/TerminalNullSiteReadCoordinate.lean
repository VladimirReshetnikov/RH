import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientSource

/-! Read a single coordinate of a weighted vector as a Gaussian sum at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinate_body_at)
open Primes (prime)
open GaussianRationalHorner (qmul)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coordinate_agrees (w f g : PTm 2) (p k F N x y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j F)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      qAgrees (Syn.shift p) (Syn.shift k)
        (visibleNat (inst2 w (var 0) (Syn.shift x) *
          entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift j)))
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (weightedVector w f (pw p k) F N x) j)) (sum g N y) := by
  refine q_agree_trans hp (visible_remainder _ _ _ _ hp (weighted_vector_at w f _ F N x j hj)) ?_
  refine q_agree_congr (visible_sum _ _ _).eqSymm (.eqRefl _) (q_agree_sum _ _ _ _ _ _ _ hp ?_)
  ipra_enter [hi] using [subst_pairT]
  rw [visible_body_at]
  exact q_agree_congr (visible_congr (coordinate_body_at w f _ _ _).eqSymm) (.eqRefl _)
    (h.allOpen.wk.impE hi)

theorem weighted_term {p k a b x y : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] qAgrees p k (visibleNat a) x)
    (hb : Γ ⊢[PRAAx] qAgrees p k (visibleNat b) y) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (a*b)) (qmul x y) :=
  RationalPrimeDivisibility.q_agree_natural_mul hp ha hb

#print axioms coordinate_agrees
#print axioms weighted_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
