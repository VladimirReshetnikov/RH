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
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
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
  have p := pw_one_le (Γ := Γ) (Common.one_le_succ K) (f+num 3)
  unfold common resolution
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (by ipra_le!) p) p) (Common.one_le_succ _))
    (pw_one_le (Common.one_le_of_pos (fact_pos _)) _)

private theorem divide (q m : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] fact m ≐ q*quo (fact m) q := by
  have eq := Common.pos_of_one_le pos
  exact (eq_of_dvd (dvd_fact (le_congr eq (.eqRefl _) h))).eqTrans
    (congrMul eq.eqSymm (congrAp2 quoF (.eqRefl _) eq.eqSymm))

theorem scale_paid (K f L d q : PTm n) (pos : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] le q (succ K)) :
    Γ ⊢[PRAAx] le (num 4*pw q (f+num 3)*pw q (f+num 3)*L) (pointScale K f L d q) ⋏
      (pw q d*pointScale K f L d q ≐ common K f L d) := by
  have eq := divide q (succ K) pos h
  unfold pointScale common
  refine .andI ?_ ?_
  · have a : Γ ⊢[PRAAx] le one (quo (fact (succ K)) q) := by
      ipra_rcases zero_or_succ (quo (fact (succ K)) q) as z | w with [eq]
      · have b := (eq.eqTrans (congrMul (.eqRefl _) z)).eqTrans (mul_zero _)
        exact le_lt_absurd _ (le_congr (.eqRefl _) b
          (Common.one_le_of_pos (fact_pos _))) (le_refl one)
      · exact Common.one_le_of_pos w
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
