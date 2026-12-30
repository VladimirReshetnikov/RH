import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianUniformSumNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentationOrder

/-! # A squared norm bound for a finite Gaussian mean

Express the mean by an equality after multiplication by the
number of terms. This avoids division of either coordinate and
works even when the mean or the bound vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

open_ipra

open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open RationalAlgebra (add_congr multiply_congr multiply_add multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply)
open RationalDivision (add_zero_right multiply_zero_left multiply_recode_left)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNormalForm (wellFormed)
open RationalOrderLaws (cancel_positive_rationalLE)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x C w : PTm n}

def timesCount (N w : PTm n) := qmul (pairT (natCode N) scalarZero) w

def hasMean (f : PTm 2) (N x w : PTm n) := sum f N x ≐ timesCount N w

ipra_subst timesCount [subst_qmul,subst_pairT,subst_natCode,subst_scalarZero]
ipra_subst hasMean [subst_sum,subst_timesCount]

theorem norm_times_count (N w : PTm n) :
    Γ ⊢[PRAAx] qnormSq (timesCount N w) ≐
      multiply (natCode N) (multiply (natCode N) (qnormSq w)) := by
  let t := natCode N
  have a := fst_pair (Γ := Γ) t scalarZero
  have b := snd_pair (Γ := Γ) t scalarZero
  have c := (multiply_congr b b).eqTrans (multiply_zero_left _)
  have e := (add_congr (multiply_congr a a) c).eqTrans (add_zero_right _)
  exact ipra_chain [norm_multiply (pairT t scalarZero) w,multiply_congr e (.eqRefl _),
    multiply_recode_left _ _,multiply_associative t t _]

theorem twice_mean_bound (hn : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] wellFormed C)
    (mean : Γ ⊢[PRAAx] hasMean f N x w) (h : Γ ⊢[PRAAx] twiceBound f N x C) :
    Γ ⊢[PRAAx] rationalLE (add (qnormSq w) (qnormSq w)) C := by
  have pos := positive_natCode_of_pos hn
  have e := (qnormSq_congr mean).eqTrans (norm_times_count N w)
  have d := (add_congr e e).eqTrans ((multiply_add _ _ _).eqSymm.eqTrans
    (multiply_congr (.eqRefl _) (multiply_add _ _ _).eqSymm))
  exact cancel_positive_rationalLE pos (cancel_positive_rationalLE pos
    (rationalLE_congr d (.eqRefl _) (twice_norm_sum hc h)))

#print axioms norm_times_count
#print axioms twice_mean_bound

end LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm
