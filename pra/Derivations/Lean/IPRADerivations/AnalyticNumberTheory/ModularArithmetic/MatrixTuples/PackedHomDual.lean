import IPRADerivations.Combinatorics.FiberTranslations
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomTranspose

/-! # Reversing source and target in a rectangular intertwiner count -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d A B : PTm n}

theorem eqb_transpose (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hb : Γ ⊢[PRAAx] lt B (size p m d)) :
    Γ ⊢[PRAAx] eqb A B ≐ eqb (transpose p m d B) (transpose p m d A) := by
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE ?_))) (.impI (transpose_eq _ _ _ Prf.hyp0.eqSymm))
  exact (transpose_transpose hp.wk.wk ha.wk.wk).eqSymm.eqTrans
    ((transpose_eq _ _ _ Prf.hyp0.eqSymm).eqTrans (transpose_transpose hp.wk.wk hb.wk.wk))

theorem homCount_dual (m d A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] homCount p m d A B ≐ homCount p d m (transpose p d d B) (transpose p m m A) := by
  unfold homCount
  refine (congrAp2 _ (transpose_size _ _ _) (.eqRefl _)).eqTrans ?_
  refine Combinatorics.FiniteRetraction.identifies_sum (.andI (transpose_permutation d m hp) ?_)
  ipra_enter [_hi] with [hp] using [subst_size,subst_shape,subst_homData,subst_inst2,subst_transpose]
  refine (homTest_at _ _ _ _ _ _).eqTrans ((eqb_transpose hp
    (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp)).eqTrans ?_)
  exact (Common.congrEqb (transpose_mul _ _ _ _ _ hp) (transpose_mul _ _ _ _ _ hp)).eqTrans
    ((congrInst2 _ (readTranspose_at _ _ _ _) (.eqRefl _)).eqTrans (homTest_at _ _ _ _ _ _)).eqSymm

theorem homCount_comm (m d A B : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] homCount p m d A B ≐ homCount p d m B A :=
  (homCount_dual _ _ _ _ (le_trans Common.one_le_two hp.andE₁)).eqTrans
    (homCount_transpose _ _ _ _ hp).eqSymm

#print axioms eqb_transpose
#print axioms homCount_dual
#print axioms homCount_comm

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
