import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGroupedMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScreenTotal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairKeyLabels

/-! # Computing a Gaussian moment before grouping by output labels

For approximation use the actual list of terms. The pair estimates
can choose the labeling independently, because the regrouping
preserves both coordinate sums at every output. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalEq)
open RationalArithmetic (add)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteSum (sum_ext subst_term termwiseEq)
open RationalMatrixFamilies (allLabels byOutput groupData subst_groupData output_total pieceSum_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {tag : PTm 2} {M N K i z : PTm n}

theorem assemble_congr {R I A B : PTm n} (s t : PTm n)
    (h : Γ ⊢[PRAAx] R ≐ A) (e : Γ ⊢[PRAAx] I ≐ B) :
    Γ ⊢[PRAAx] assemble R I s t ≐ assemble A B s t := by
  ipra_rw [h,e] using [subst_assemble]

private theorem total_congr {X Y : PTm n} (s : PTm n) (h : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] total X s s ≐ total Y s s := by
  ipra_rw [h] using [subst_total]

theorem grouped_output_at (X Y : PTm 2) (s x y : PTm n)
    (h : Γ ⊢[PRAAx] covers tag N K (pairT i z)) :
    Γ ⊢[PRAAx] inst2 (grouped (byOutput tag X) (byOutput tag Y)) i
      (groupedData s K (groupData N s z x) (groupData N s z y)) ≐
      inst2 (grouped X Y) i (groupedData s N x y) := by
  refine (grouped_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _ _ _).eqSymm)
  have a := (output_total X s x h).eqTrans (pieceSum_at X _ _ _ _).eqSymm
  have b := (output_total Y s y h).eqTrans (pieceSum_at Y _ _ _ _).eqSymm
  exact assemble_congr _ _ a b

theorem output_moment (X Y : PTm 2) (s x y : PTm n)
    (h : Γ ⊢[PRAAx] allLabels tag M N K z) :
    let R := byOutput tag X
    let I := byOutput tag Y
    let u := groupData N s z x
    let v := groupData N s z y
    Γ ⊢[PRAAx] rationalLE (secondMoment (grouped X Y) s M (groupedData s N x y))
      (add (diagonalTotal R I M s K u v) (mixedTotal R I M s K u v)) := by
  intro R I u v
  refine rationalLE_congr ?_ (.eqRefl _) (grouped_moment R I M s K u v)
  apply sum_ext
  unfold u v termwiseEq
  ipra_enter [hi] using [subst_rationalEq,subst_term,subst_groupedData,subst_groupData]
  apply rationalEq_of_eq
  refine (levelEnergy_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (levelEnergy_at _ _ _ _).eqSymm)
  have c := h.allOpen.wk.impE hi
  exact total_congr _ (grouped_output_at X Y _ _ _ c)

#print axioms output_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
