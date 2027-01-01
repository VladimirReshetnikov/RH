import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalClassIndicator
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Foundations.LabelGrid

/-! # A table of scaled coefficients by row and class

For each row h, sum the coefficients at the indices whose label is a.
The common label program reads the index, row, translation and parameter.
The group order scales the rational sum before its Gaussian embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell table subst_table gridLabels)
open GaussianRationalFiniteSum (termsEqual subst_termsEqual term_equal_at)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalGaussianEmbedding (embed subst_embed embed_congr)
open RationalPermutationSum (atIndex atIndex_at)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u d h a : PTm n}

private def classGridBody (G : PTm 4) (c : PTm 2) : PTm 3 :=
  let N := fstT (fstT (var 2))
  let w := sndT (fstT (var 2))
  let s := fstT (sndT (var 2))
  let y := sndT (sndT (var 2))
  embed (multiply (natCode N)
    (sum (atIndex (kernelWeight c classIndicator) (gridLabels G)) N
      (pairT (pairT (pairT (var 0) s) y) (pairT w (pairT (var 1) zero)))))

def classGrid (G : PTm 4) (c : PTm 2) (u d N w s y : PTm n) : PTm n :=
  table (classGridBody G c) u d (pairT (pairT N w) (pairT s y))

ipra_subst classGrid [subst_table]

theorem class_grid_at (G : PTm 4) (c : PTm 2) (N w s y : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (ha : Γ ⊢[PRAAx] lt a d) :
    Γ ⊢[PRAAx] cell (classGrid G c u d N w s y) h a ≐
      embed (multiply (natCode N)
        (sum (atIndex (kernelWeight c classIndicator) (gridLabels G)) N
          (pairT (pairT (pairT h s) y) (pairT w (pairT a zero))))) := by
  ipra_table hh ha [classGridBody,subst_embed,subst_multiply,subst_natCode,subst_sum]

/-- A separate label program for one row suffices if it agrees with the
common program throughout the summation range. -/
theorem class_grid_specialize (G : PTm 4) (c F : PTm 2) (N w s y x : PTm n)
    (hh : Γ ⊢[PRAAx] lt h u) (ha : Γ ⊢[PRAAx] lt a d)
    (same : Γ ⊢[PRAAx] termsEqual (gridLabels G) F N (pairT (pairT h s) y) x) :
    Γ ⊢[PRAAx] cell (classGrid G c u d N w s y) h a ≐
      embed (multiply (natCode N)
        (sum (atIndex (kernelWeight c classIndicator) F) N (pairT x (pairT w (pairT a zero))))) := by
  refine (class_grid_at G c N w s y hh ha).eqTrans (embed_congr (multiply_congr (.eqRefl _) ?_))
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [ht] with [same] using [subst_termsEqual,subst_pairT]
  have e := term_equal_at _ _ _ _ _ _ same ht
  exact (atIndex_at _ _ _ _ _).eqTrans
    ((congrInst3 _ (.eqRefl _) e (.eqRefl _)).eqTrans (atIndex_at _ _ _ _ _).eqSymm)

#print axioms subst_classGrid
#print axioms class_grid_at
#print axioms class_grid_specialize

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
