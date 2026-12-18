import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomTranspose
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSupport

/-! # Testing support against the transpose family -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m W d t T C N : PTm n}

theorem homCount_transpose_source (m W : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) :
    Γ ⊢[PRAAx] homCount p m d W (transpose p d d C) ≐ homCount p m d (transpose p m m W) C := by
  refine (homCount_transpose _ _ _ _ hp).eqTrans ?_
  ipra_rw [transpose_transpose (le_trans Common.one_le_two hp.andE₁) hc] using [subst_homCount]

theorem homSupport_of_transpose (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one) :
    Γ ⊢[PRAAx] homSupport p N t d (transpose p t t T) (transpose p d d C) ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,ht,hc,h] using
    [subst_homSupport,subst_testTargets,subst_transpose,subst_size]
  refine testTargets_intro ?_
  ipra_enter [hw,e] with [hp,ht,hc,h,hm] using
    [subst_homSupport,subst_homCount,subst_transpose,subst_size]
  exact (homCount_transpose_source _ _ hp ht).eqTrans
    (homSupport_at h hm (transpose_lt _ _ _ (le_trans Common.one_le_two hp.andE₁))
      ((homCount_transpose_source _ _ hp hc).eqSymm.eqTrans e))

theorem homSupport_transpose (N : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (hc : Γ ⊢[PRAAx] lt C (size p d d)) :
    Γ ⊢[PRAAx] homSupport p N t d T C ≐
      homSupport p N t d (transpose p t t T) (transpose p d d C) := by
  ipra_cases (homSupport_cases p N t d T C) as [off,on] with [hp,ht,hc]
  · ipra_cases (homSupport_cases p N t d (transpose p t t T) (transpose p d d C))
      as [zero,one] with [hp,ht,hc,off]
    · exact off.eqTrans zero.eqSymm
    have u := le_trans Common.one_le_two hp.andE₁
    have v := homSupport_of_transpose hp (transpose_lt _ _ _ u) (transpose_lt _ _ _ u) one
    ipra_rw [transpose_transpose u ht,transpose_transpose u hc] at v using [subst_homSupport]
    exact Foundations.BoundedReflection.one_ne_zero _ (v.eqSymm.eqTrans off)
  exact on.eqTrans (homSupport_of_transpose hp ht hc on).eqSymm

#print axioms homCount_transpose_source
#print axioms homSupport_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
