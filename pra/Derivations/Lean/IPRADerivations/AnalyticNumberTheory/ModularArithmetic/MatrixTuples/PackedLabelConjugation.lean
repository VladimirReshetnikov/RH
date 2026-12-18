import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomDual
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSupportTranspose

/-! # Changing the companion label by a similarity -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t d T C D K J : PTm n}

theorem homCount_label (t T : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (b : Γ ⊢[PRAAx] basisChange p d K J) (e : Γ ⊢[PRAAx] conjugate p d K J C ≐ D) :
    Γ ⊢[PRAAx] homCount p t d T C ≐ homCount p t d T D := by
  ipra_rw [e.eqSymm] using [subst_homCount]
  exact (homCount_comm _ _ _ _ hp).eqTrans
    ((conjugate_count _ _ _ hp.andE₁ b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂
      (basisChange_reverse hp.andE₁ b)).eqSymm.eqTrans (homCount_comm _ _ _ _ hp))

theorem homSupport_label_of (hp : Γ ⊢[PRAAx] Primes.prime p)
    (b : Γ ⊢[PRAAx] basisChange p d K J) (e : Γ ⊢[PRAAx] conjugate p d K J C ≐ D)
    (h : Γ ⊢[PRAAx] homSupport p N t d T C ≐ one) :
    Γ ⊢[PRAAx] homSupport p N t d T D ≐ one := by
  refine homSupport_intro ?_
  ipra_enter [hm] with [hp,b,e,h] using
    [subst_homSupport,subst_testTargets,subst_basisChange,subst_conjugate]
  refine testTargets_intro ?_
  ipra_enter [hw,x] with [hp,b,e,h,hm] using
    [subst_homSupport,subst_homCount,subst_size,subst_basisChange,subst_conjugate]
  exact homSupport_at h hm hw ((homCount_label _ _ hp b e).eqTrans x)

theorem homSupport_label (N t T : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (b : Γ ⊢[PRAAx] basisChange p d K J) (e : Γ ⊢[PRAAx] conjugate p d K J C ≐ D) :
    Γ ⊢[PRAAx] homSupport p N t d T C ≐ homSupport p N t d T D := by
  ipra_cases (homSupport_cases p N t d T C) as [off,on] with [hp,hc,b,e]
  · ipra_cases (homSupport_cases p N t d T D) as [zero,one] with [hp,hc,b,e,off]
    · exact off.eqTrans zero.eqSymm
    have a : _ ⊢[PRAAx] basisChange p d J K :=
      .andI b.andE₂.andE₁ (.andI b.andE₁ (basisChange_reverse hp.andE₁ b))
    have v := (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) e.eqSymm) (.eqRefl _)).eqTrans
      (conjugate_inverse hp.andE₁ b.andE₂.andE₂ hc)
    exact Foundations.BoundedReflection.one_ne_zero _ ((homSupport_label_of hp a v one).eqSymm.eqTrans off)
  exact on.eqTrans (homSupport_label_of hp b e on).eqSymm

theorem homTests_transpose (N : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (b : Γ ⊢[PRAAx] basisChange p d K J) (e : Γ ⊢[PRAAx] conjugate p d K J (transpose p d d C) ≐ C) :
    Γ ⊢[PRAAx] homCount p t d (transpose p t t T) C ≐ homCount p t d T C ⋏
      homSupport p N t d (transpose p t t T) C ≐ homSupport p N t d T C := by
  have u := le_trans Common.one_le_two hp.andE₁
  exact .andI ((homCount_transpose _ _ _ _ hp).eqTrans (homCount_label _ _ hp b e)).eqSymm
    ((homSupport_transpose _ hp ht hc).eqTrans (homSupport_label _ _ _ hp (transpose_lt _ _ _ u) b e)).eqSymm

#print axioms homCount_label
#print axioms homSupport_label
#print axioms homTests_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
