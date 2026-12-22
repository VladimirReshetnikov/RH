import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRank

/-! A common denominator across all complete residue boxes. A
channel at q has q^d entries. Using ((K+1)!/q)^d as a factor in
its point scale gives exactly the same normalization after summing
for every q ≤ K+1. The extra factor pays both affine errors. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive factorial_quotient)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def resolution (K f L : PTm n) :=
  let C := pw (succ K) (f+num 3)
  num 4*C*C*succ L

def common (K f L d : PTm n) :=
  resolution K f L*pw (fact (succ K)) d

def pointScale (K f L d q : PTm n) :=
  resolution K f L*pw (quo (fact (succ K)) q) d

ipra_subst resolution
ipra_subst common [subst_resolution,fact]
ipra_subst pointScale [subst_resolution,fact]

theorem common_positive (K f L d : PTm n) :
    Γ ⊢[PRAAx] le one (common K f L d) := by
  ipra_pos [factorial_positive (Γ := Γ) (succ K)] using [common, resolution]

theorem scale_paid (K f L d q : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] le q (succ K)) :
    Γ ⊢[PRAAx] le (num 4*pw q (f+num 3)*pw q (f+num 3)*L) (pointScale K f L d q) ⋏
      (pw q d*pointScale K f L d q ≐ common K f L d) := by
  have eq := (factorial_quotient _ _ pos h).eqSymm
  unfold pointScale common
  refine .andI ?_ ?_
  · have a := OrderTactics.one_le_of_mul_right
      (le_congr (.eqRefl _) eq (factorial_positive (succ K)))
    have b := pw_le_pw (f+num 3) h
    have r := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul
      (le_refl (Γ := Γ) (num 4)) b) b) (le_succ_self (Γ := Γ) L)
    exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul r (pw_one_le a d))
  · refine Prf.eqTrans ?_ (congrMul (.eqRefl _)
      ((congrAp2 powF (.eqRefl d) eq).eqTrans (pw_mul_bases _ _ _)).eqSymm)
    ipra_ring

#print axioms common_positive
#print axioms scale_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
