import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOffAxisReportCollar

/-! Decide whether the original signed-coordinate report vertex is
already discharged by the off-axis collar. For nonzero ordinate the
inverse height is the least positive integer that covers the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOffAxisBandDecision

open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalPoleOrdinateFloor (height height_positive)
open RetainedOffAxisReportCollar (shift precisionPays minimum)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianRootSchedule (binaryLength)
open RetainedReportVertexMinimum (minimumAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubledHeight (S H j : PTm n) := height (two*j) (S*(two*H))

/-- The ceiling of S divided by the doubled absolute height. -/
def rate (S H j : PTm n) := succ (quo (pred S) (doubledHeight S H j))

theorem positive_height (S H j : PTm n) (hn : Γ ⊢[PRAAx] neg (j ≐ S*H)) :
    Γ ⊢[PRAAx] le one (doubledHeight S H j) := by
  apply height_positive
  refine .impI (.impE hn.wk (Common.two_mul_cancel ?_))
  exact (Prf.hyp0 : (two*j ≐ S*(two*H))::Γ ⊢[PRAAx] _).eqTrans (by ipra_ring)

theorem rate_covers (S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hn : Γ ⊢[PRAAx] neg (j ≐ S*H)) :
    Γ ⊢[PRAAx] le S (rate S H j*doubledHeight S H j) :=
  le_congr (Common.pos_of_one_le hS).eqSymm (mul_comm _ _)
    (Division.lt_mul_succ_quo (x := pred S) (Common.pos_of_one_le (positive_height S H j hn)))

theorem rate_least (S H j R : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hn : Γ ⊢[PRAAx] neg (j ≐ S*H))
    (h : Γ ⊢[PRAAx] le S (R*doubledHeight S H j)) : Γ ⊢[PRAAx] le (rate S H j) R :=
  Division.quo_lt_of_lt_mul (Common.pos_of_one_le (positive_height S H j hn))
    (le_congr (Common.pos_of_one_le hS) (mul_comm _ _) h)

/-- Only the axis itself, an under-resolved original sample, or a
horizontal displacement wider than the paid band remains to be tested. -/
def outsideBand (q J L S i j : PTm n) : Fm PTm n :=
  let H := J+num 8
  let E := shift q J (rate S H j)
  (j ≐ S*H) ⋎ lt (precisionExponentT q L H) (binaryLength (num 8*(two*E))+num 539) ⋎
    lt S (num 4*E*height i S)

theorem minimum_of_outside (q J L S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (other : Γ ⊢[PRAAx] outsideBand q J L S i j ⟶
      minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let R := rate S H j
  let E := shift q J R
  let t := precisionExponentT q L H
  let c := binaryLength (num 8*(two*E))+num 539
  let w := num 4*E*height i S
  let Δ := neg (j ≐ S*H) :: Γ
  let Θ := le c t :: Δ
  refine (eq_or_ne j (S*H)).orE (other.wk.impE (.orI₁ Prf.hyp0)) ?_
  have bound := rate_covers (Γ := Δ) S H j hS.wk Prf.hyp0
  refine (lt_or_le (Γ := Δ) t c).orE (other.wk.wk.impE (.orI₂ (.orI₁ Prf.hyp0))) ?_
  refine (lt_or_le (Γ := Θ) S w).orE (other.wk.wk.wk.impE (.orI₂ (.orI₂ Prf.hyp0))) ?_
  exact minimum q J L S i j R hq.wk.wk.wk hS.wk.wk.wk hj.wk.wk.wk (Common.one_le_succ _)
    bound.wk.wk Prf.hyp0 (Prf.hyp0 (Γ := Δ) (φ := le c t)).wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOffAxisBandDecision
