import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFrameLevel

/-! Count tuples of allowed labels with at least one
primitive member. Use a common denominator for the lower
weight of each label and keep the two losses separate. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RegularFrame

private theorem extend (p D A E i : PTm n) (upper : Γ ⊢[PRAAx] le A D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*A+E*D))
    (ih : Γ ⊢[PRAAx] le (p*pw D i) (p*pw A i+i*E*pw D i)) :
    Γ ⊢[PRAAx] le (p*pw D (succ i)) (p*pw A (succ i)+succ i*E*pw D (succ i)) := by
  have bound := pw_le_pw i upper
  ipra_rw* [pw_succ]
  ipra_le 𝔞 D*sl ih + 𝔞 (pw A i)*sl lower + 𝔞 E*𝔞 D*sl bound

theorem shortfall (p D A E s : PTm n) (upper : Γ ⊢[PRAAx] le A D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*A+E*D)) :
    Γ ⊢[PRAAx] le (p*pw D s) (p*pw A s+s*E*pw D s) := by
  ipra_induct_upto s
  · ipra_rw [pw_zero,pw_zero]
    ipra_le!
  · ipra_step [ih,hi] with [lower,upper]
    exact extend _ _ _ _ _ upper lower ih

theorem good_mass (p D w a c j E s : PTm n)
    (upper : Γ ⊢[PRAAx] le (a*w) D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*(a*w)+E*D))
    (cover : Γ ⊢[PRAAx] le (pw a s) (j+pw c s)) :
    Γ ⊢[PRAAx] le (p*pw D s) (p*(j*pw w s)+p*pw (c*w) s+s*E*pw D s) := by
  have h := shortfall p D (a*w) E s upper lower
  ipra_rw [pw_mul_bases] at h
  ipra_rw [pw_mul_bases]
  ipra_le sl h + 𝔞 p*𝔞 (pw w s)*sl cover

theorem share (p D G R K w a c j E s : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one D)
    (upper : Γ ⊢[PRAAx] le (a*w) D)
    (lower : Γ ⊢[PRAAx] le (p*D) (p*(a*w)+E*D))
    (cover : Γ ⊢[PRAAx] le (pw a s) (j+pw c s))
    (mass : Γ ⊢[PRAAx] le (R*pw D s+G*(j*pw w s)) (G*pw D s))
    (rare : Γ ⊢[PRAAx] le (K*K*pw (c*w) s) (pw D s))
    (level : Γ ⊢[PRAAx] le (K*K*s*E) p) :
    Γ ⊢[PRAAx] le (K*K*R) (G*two) := by
  have h := good_mass _ _ _ _ _ _ _ _ upper lower cover
  refine Common.mul_cancel_le hp (Common.mul_cancel_le (pw_one_le hd s) ?_)
  ipra_le 𝔞 p*𝔞 K*𝔞 K*sl mass + 𝔞 G*𝔞 K*𝔞 K*sl h +
    𝔞 p*𝔞 G*sl rare + 𝔞 G*𝔞 (pw D s)*sl level

#print axioms shortfall
#print axioms good_mass
#print axioms share

end RegularFrame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
