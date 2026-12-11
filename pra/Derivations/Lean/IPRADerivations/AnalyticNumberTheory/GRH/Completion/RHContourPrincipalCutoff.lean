import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrincipalStage
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightVaryingMomentName

/-! A single cutoff for the two fixed-gap Euler comparisons. Its binary
length is bounded by a static multiple of the requested accuracy scale. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianDyadicHyperbolaTail (thresholdAt highScaleAt lowScaleAt splitAt)
open GaussianDyadicRowTail (cutoff)
open GaussianDyadicPrefixBounds (cap)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open PrincipalRightVaryingMomentName (momentCutoff)
open RetainedVaryingEulerLogTail (rate mass)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def hi (R A : PTm n) := two*(A*(two*cap A R)*unit R)
private def lo (R A : PTm n) := A*(num 4*(A*unit R))
private def cost (R A : PTm n) :=
  (two+binaryLength (hi R A)+binaryLength (lo R A)+binaryLength (two*(A*R)))*(two+R)*(two+R)

def extra : PTm n := binaryLength (cost (rate one zero) (mass one zero))

private theorem bits (x k : PTm n) (h : Γ ⊢[PRAAx] le x (unit k)) :
    Γ ⊢[PRAAx] le (binaryLength x) k := by
  refine (lt_or_le k (binaryLength x)).orE ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x k Prf.hyp0) h.wk)

private theorem threshold_bits (m R A : PTm n) :
    Γ ⊢[PRAAx] le (thresholdAt R A A (unit m)) (unit (succ m*cost R A)) := by
  let h := highScaleAt R A A (unit m)
  let l := lowScaleAt R A A (unit m)
  have hh : Γ ⊢[PRAAx] le h (m+binaryLength (hi R A)) :=
    bits _ _ (le_congr (.eqRefl _) (pw_add two m _).eqSymm
      (mul_le_mul_left (unit m) (binary_length_correct (hi R A)).andE₁))
  have hl : Γ ⊢[PRAAx] le l (m+(h*R+binaryLength (lo R A))) :=
    bits _ _ (le_congr (.eqRefl _) (pw_add two m _).eqSymm
      (mul_le_mul_left (unit m) (le_congr (.eqRefl _) (pw_add two (h*R) _).eqSymm
        (mul_le_mul_left (unit (h*R)) (binary_length_correct (lo R A)).andE₁))))
  have total : Γ ⊢[PRAAx] le (h*R+l*R) (succ m*cost R A) := by
    have h₁ := Common.add_le_add (mul_le_mul_right R hh) (mul_le_mul_right R hl)
    have h₂ := mul_le_mul_right (R*R) hh
    unfold cost
    ipra_le! with [h₁,h₂]
  exact le_congr (pw_add two (h*R) (l*R)) (.eqRefl _) (unit_monotone total)

theorem paid (m t : PTm n) (ht : Γ ⊢[PRAAx] le (m+extra) t) :
    Γ ⊢[PRAAx] le (thresholdAt (rate one zero) (mass one zero) (mass one zero) (unit m))
        (cutoff one (unit t)) ⋏
      le (momentCutoff m one zero) (cutoff one (unit t)) := by
  let R : PTm n := rate one zero
  let A : PTm n := mass one zero
  have hcost : Γ ⊢[PRAAx] le (succ m*cost R A) (unit t*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm
      (le_trans (le_congr (.eqRefl _) (pw_add two m extra).eqSymm
        (Common.mul_le_mul (RationalClosure.succ_le_two_pow m) (binary_length_correct (cost R A)).andE₁))
        (unit_monotone ht))
  have hm : Γ ⊢[PRAAx] le ((succ (succ m)+binaryLength (two*(A*R)))*R) (succ m*cost R A) := by
    unfold cost
    ipra_le!
  exact .andI (le_trans (threshold_bits m R A) (unit_monotone hcost))
    (unit_monotone (le_trans hm hcost))

#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrincipalCutoff
