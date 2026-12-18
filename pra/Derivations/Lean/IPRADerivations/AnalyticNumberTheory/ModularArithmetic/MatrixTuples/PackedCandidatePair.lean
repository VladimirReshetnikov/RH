import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTranspose

/-! # Separating the free matrix from the coefficient word of a lift -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd pair_eta pair_lt fst_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_prefix digit_quotient)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k i a F : PTm n}

def coefficients (p m d i : PTm n) := quo i (size p d m)

def candidatePair (p m d F a : PTm n) := a * size p d m + transpose p m d F

ipra_subst coefficients [subst_size]
ipra_subst candidatePair [subst_size,subst_transpose]

theorem candidates_pair_size (p m d k : PTm n) :
    Γ ⊢[PRAAx] candidates p m d k ≐ size p d k * size p d m :=
  (congrMul (transpose_size _ _ _) (.eqRefl _)).eqTrans (IPRA.mul_comm _ _)

theorem coefficients_lt (hp : Γ ⊢[PRAAx] le one p) (hi : Γ ⊢[PRAAx] lt i (candidates p m d k)) :
    Γ ⊢[PRAAx] lt (coefficients p m d i) (size p d k) :=
  fst_lt (Common.pos_of_one_le (pw_one_le (pw_one_le hp _) _))
    (lt_congr (.eqRefl _) (candidates_pair_size _ _ _ _) hi)

theorem candidatePair_lt (m F : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a (size p d k)) :
    Γ ⊢[PRAAx] lt (candidatePair p m d F a) (candidates p m d k) :=
  lt_congr (.eqRefl _) (candidates_pair_size _ _ _ _).eqSymm (pair_lt ha (transpose_lt _ _ _ hp))

theorem coefficients_pair (m d F a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] coefficients p m d (candidatePair p m d F a) ≐ a :=
  pair_fst (Common.pos_of_one_le (pw_one_le (pw_one_le hp _) _)) (transpose_lt _ _ _ hp)

theorem transpose_prefix (d m i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] transpose p d m i ≐ transpose p d m (rem i (size p d m)) := by
  refine ext hp (transpose_lt _ _ _ hp) (transpose_lt _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_transpose,subst_size]
  refine (transpose_at _ hp hi hj).eqTrans ((entry_digit _ _ hp hj).eqTrans ?_)
  exact (coef_congr (.eqRefl _) (digit_prefix _ (pw_one_le hp _) hi).eqSymm (.eqRefl _)).eqTrans
    ((entry_digit _ _ hp hj).eqSymm.eqTrans (transpose_at _ hp hi hj).eqSymm)

theorem transpose_pair_upper (a : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hf : Γ ⊢[PRAAx] lt F (size p m d)) :
    Γ ⊢[PRAAx] transpose p d m (candidatePair p m d F a) ≐ F :=
  (transpose_prefix _ _ _ hp).eqTrans ((transpose_eq _ _ _ (pair_snd
    (Common.pos_of_one_le (pw_one_le (pw_one_le hp _) _)) (transpose_lt _ _ _ hp))).eqTrans
    (transpose_transpose hp hf))

theorem candidatePair_eta (m d i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] candidatePair p m d (transpose p d m i) (coefficients p m d i) ≐ i := by
  have h := Common.pos_of_one_le (pw_one_le (pw_one_le hp d) m)
  exact (congrAdd (.eqRefl _) ((transpose_eq _ _ _ (transpose_prefix _ _ _ hp)).eqTrans
    (transpose_transpose hp (div_mod_at h).andE₂))).eqTrans (pair_eta h i).eqSymm

theorem lower_coefficients (U S : PTm 2) (m d t k i w z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lower U S p m d t k i w z ≐
      lower U S p zero d t k (coefficients p m d i) w z := by
  refine matrixSum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [hj] with [hp] using [subst_lowerData,subst_coefficients,subst_inst2]
  refine (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (lowerTerm_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  exact mul_eq _ _ _ _ (.eqRefl _) (congrInst2 _
    ((digit_quotient _ _ _ (pw_one_le hp _)).eqSymm.eqTrans
      (coef_congr (.eqRefl _) (.eqRefl _) (zero_add _).eqSymm)) (.eqRefl _))

#print axioms transpose_pair_upper
#print axioms candidatePair_eta
#print axioms lower_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
