import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithClassCoverage

/-! The full two-prime isometry count on the original ranks
factors through the quotient search and the target order. After
weighting, the target denominator times a single bit remains. -/

set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open SpreadNeighborSplitChart (halfRank)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k q l : PTm n}

def rankWeight (s e p k : PTm n) := inst2 weights (classIndex s e p k) (data s e p)

ipra_subst rankWeight [subst_inst2,subst_classIndex,subst_data]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q) (hl : Γ ⊢[PRAAx] le l (halfRank s e))
include hp hk

theorem rankWeight_exact :
    Γ ⊢[PRAAx] rankWeight s e p k * isoCount s e p k p k ≐ common s e p := by
  have a := class_complete s e hp hk
  have d := same_order s e hp (class_kept s e a.andE₁).andE₁ hp hk a.andE₂
  exact (congrMul (.eqRefl _) d.eqSymm).eqTrans (weight_exact s e hp a.andE₁)

include hq hl

theorem isoCount_formula :
    Γ ⊢[PRAAx] isoCount s e p k q l ≐
      eqb (rankMate s e p q k) (classIndex s e q l) * isoCount s e q l q l := by
  have a := rankMate_criterion s e hp hq hk hl
  ipra_cases (lt_or_le zero (isoCount s e p k q l)) as [h,z] with [hp,hk,hq,hl,a]
  · have r := related_symm s e hp hk hq hl h
    ipra_rw [eqb_of_eq (a.andE₁.impE h),one_mul]
    exact isoCount_left s e hq hl hp hk hq hl r
  · have b : le (isoCount s e p k q l) zero :: Γ ⊢[PRAAx]
        neg (rankMate s e p q k ≐ classIndex s e q l) :=
      .impI (lt_irrefl zero _ (le_trans (a.andE₂.wk.impE Prf.hyp0) z.wk))
    ipra_rw [eqb_of_ne b,zero_mul]
    exact le_antisymm z (zero_le _)

theorem rankWeight_indicator :
    Γ ⊢[PRAAx] rankWeight s e q l * isoCount s e p k q l ≐
      eqb (rankMate s e p q k) (classIndex s e q l) * common s e q := by
  ipra_rw [isoCount_formula s e hp hk hq hl,← rankWeight_exact s e hq hl]
  ipra_ring

#print axioms rankWeight_exact
#print axioms isoCount_formula
#print axioms rankWeight_indicator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
