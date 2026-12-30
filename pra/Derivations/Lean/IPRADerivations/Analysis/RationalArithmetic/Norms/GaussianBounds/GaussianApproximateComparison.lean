import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianAbsoluteToRelative
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRelativeMean
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # Contraction from two approximate sum identities

One sum approximates the target times the sample count. The
second sum nearly vanishes. Only the difference between their
terms has to be small at every sample. The errors of the two
sum identities are each measured once, after summation. -/

set_option autoImplicit false
set_option maxHeartbeats 1760000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (timesCount)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub subst_qsub bounded distanceBounded qnormSq squaredTolerance)
open GaussianRationalRelativeTwoTerm (relative_add)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalArgmin (rationalLE)
open RationalArithmetic (add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N H E F L x y w B T : PTm n} {U V : PTm 2}

theorem sum_sub (U V : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (qsub U V) N x ≐ qsub (sum U N x) (sum V N x) := by
  ipra_qsum_congr [_hi]
  simp only [inst2,subst_qsub]
  exact .eqRefl _

private theorem split_error (a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub a b) c ≐ qsub a (qsub b c) := by ipra_gauss_eq

theorem total_error (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y))
    (first : Γ ⊢[PRAAx] distanceBounded (timesCount N w) (sum U N x) (E*B) (L*T))
    (second : Γ ⊢[PRAAx] bounded (sum V N x) (F*B) (L*T)) :
    Γ ⊢[PRAAx] relative (qsub (timesCount N w) (sum (qsub U V) N x)) (E+F) L y := by
  have u := relative_of_absolute ht hl first hy
  have v := relative_of_absolute ht hl second hy
  have e := (split_error (Γ := Γ) (timesCount N w) (sum U N x) (sum V N x)).eqTrans
    (qsub_congr (.eqRefl _) (sum_sub U V N x).eqSymm)
  exact relative_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) (relative_add _ _ _ _ _ _ u v)

theorem comparison_contraction
    (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      relative (inst2 (qsub U V) (var 0) (Syn.shift x)) (Syn.shift H) (Syn.shift L) (Syn.shift y)))
    (first : Γ ⊢[PRAAx] distanceBounded (timesCount N w) (sum U N x) (E*B) (L*T))
    (second : Γ ⊢[PRAAx] bounded (sum V N x) (F*B) (L*T))
    (room : Γ ⊢[PRAAx] le (two * (N*H + (E+F))) (N*L)) :
    Γ ⊢[PRAAx] rationalLE (add (qnormSq w) (qnormSq w)) (qnormSq y) := by
  refine half_norm (Common.one_le_mul _ _ hn hl) ?_
    (approximate_mean terms (total_error ht hl hy first second))
  refine le_trans ?_ (sq_le_sq room)
  let W := N*H+(E+F)
  have a := le_add_right (Γ := Γ) (W*W+W*W) (W*W+W*W)
  exact le_congr (.eqRefl _) (by dsimp only [W]; ipra_ring) a

#print axioms sum_sub
#print axioms total_error
#print axioms comparison_contraction

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
