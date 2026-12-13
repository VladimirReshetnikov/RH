import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousMask

/-! The rectangular kernel series is exactly the homogeneous part of
the scalar exponential on the two power vectors. Transposition swaps them. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelValue (M m N U d y z : PTm n) :=
  iterated (GaussianRationalFubini.rowBody kernelBody) (pw (succ d) N) (pw (succ d) U)
    (kernelData M m N U d) y z
ipra_subst kernelValue [subst_iterated,subst_kernelData]

def vectorPair (M m N U d y z : PTm n) :=
  bilinearData M m (powerVector (succ d) z U) (powerVector (succ d) y N)
ipra_subst vectorPair [subst_bilinearData,subst_powerVector]

theorem kernel_word (M m N U d y z i : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) N)) :
    Γ ⊢[PRAAx] qmul (power y i) (kernelSeries M m N U d i z) ≐
      inst2 (homogeneousBody pairingBody) i
        (homogeneousData (vectorPair M m N U d y z) (succ d) N d) := by
  ipra_cases (eq_or_ne (digitTotal (succ d) N i) d) as [hd,bad] with [h,hi]
  · refine Prf.eqTrans ?_ (homogeneous_hit _ _ _ _ _ _ hd).eqSymm
    exact (qmul_congr (.eqRefl _) (kernel_series_valid _ _ _ _ _ _ _ h hd)).eqTrans
      (exponential_word_kronecker _ _ _ _ _ _ _ _ _ (digit_word _ _ _ hi hd) h).eqSymm
  · exact (qmul_congr (.eqRefl _) (kernel_series_zero _ _ _ _ _ _ _ bad)).eqTrans
      ((qmul_zero_right _).eqTrans (homogeneous_miss _ _ _ _ _ _ bad).eqSymm)

theorem kernel_expansion (M m N U d y z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] kernelValue M m N U d y z ≐
      homogeneous pairingBody (vectorPair M m N U d y z) (succ d) N d := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_linearInRange,subst_homogeneousData,subst_vectorPair,
    subst_kernelData,subst_pairT,pw,subst_ap2]
  exact (axis_term_at _ _ _ _ _ _).eqTrans (kernel_word _ _ _ _ _ _ _ _ h hi)

theorem kernel_value_transpose (M m N U d y z : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] kernelValue M m N U d y z ≐
      kernelValue (sparseTranspose M m N U) N U N d z y := by
  refine (kernel_expansion _ _ _ _ _ _ _ h).eqTrans ?_
  refine Prf.eqTrans ?_ (kernel_expansion _ _ _ _ _ _ _ (sparse_transpose_range _ _ _ _)).eqSymm
  exact homogeneous_transpose _ _ _ _ _ _ _ _ h (le_refl _)

#print axioms kernel_word
#print axioms kernel_expansion
#print axioms kernel_value_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
