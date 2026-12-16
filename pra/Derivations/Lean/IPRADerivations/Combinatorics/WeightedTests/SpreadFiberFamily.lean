import IPRADerivations.Combinatorics.WeightedTests.SpreadFourthSum
import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionFibers
import IPRADerivations.Combinatorics.WeightedTests.SpreadReciprocalWeights

/-! # Compare a selected total with a weighted family

Each input has an output and a label. Use the output fibers to
dominate the selected terms and the label fibers to count reciprocal
weights. The size can be rational. Multiply the reciprocal weights by
its denominator before both the count and the row comparison.
A separate multiplier clears the denominators of the inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (total restrict_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (U : PTm 2) : PTm 2 :=
  fstT (var 1) * inst2 U (var 0) (sndT (var 1))

theorem scaled_at (U : PTm 2) (j c y : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaled U) j (pairT c y) ≐ c * inst2 U j y := by
  ipra_eval [scaled]
  change Γ ⊢[PRAAx] c * inst2 U j (sndT (pairT c y)) ≐ _
  ipra_pair_simp using [subst_inst2]

theorem total_scaled (U g : PTm 2) (M c y u : PTm n) :
    Γ ⊢[PRAAx] total (scaled U) g M (pairT c y) u ≐ c * total U g M y u := by
  unfold total
  ipra_sum_lin on M [hj]
  ipra_rw [restrict_at,restrict_at,scaled_at]
  ipra_ring

structure Family (n : ℕ) where
  tag : PTm 2
  out : PTm 2
  weight : PTm 2
  divisor : PTm 2
  input : PTm n
  labels : PTm n
  size : PTm n
  normalizer : PTm n
  factor : PTm n
  tagArg : PTm n
  outArg : PTm n
  weightArg : PTm n
  divisorArg : PTm n

namespace Family

def test (a : Family n) (U g : PTm 2) (M y u t A B : PTm n) :=
  let Y := denominator a.divisor a.input a.divisorArg
  let V := scaled (reciprocal a.divisor)
  let w := pairT a.normalizer (pairT a.input a.divisorArg)
  le one a.factor ⋏ le one a.size ⋏ le one a.labels ⋏
  (Fm.all (lt (var 0) (Syn.shift a.input) ⟶
    le one (inst2 a.divisor (var 0) (Syn.shift a.divisorArg)))) ⋏
  covers a.out a.input M a.outArg ⋏
  dominatesPortion a.out a.weight (scaled U) g a.input M a.outArg a.weightArg (pairT a.factor y) u ⋏
  covers a.tag a.input a.labels a.tagArg ⋏
  counts a.tag V a.input a.labels a.tagArg w t a.size Y ⋏
  rows a.tag a.weight V a.input a.tagArg a.weightArg w t a.size Y a.labels A (a.factor * B)

theorem bound {a : Family n} {U g : PTm 2} {M y u t A B : PTm n}
    (ht : Γ ⊢[PRAAx] le one t) (h : Γ ⊢[PRAAx] a.test U g M y u t A B) :
    Γ ⊢[PRAAx] le (A * total U g M y u) B := by
  unfold test at h
  ipra_rcases h as ⟨hc,hp,hJ,hd,out,dom,tag,cap,row⟩
  have pos := Common.one_le_mul _ _ hp (denominator_pos hd)
  have upper := fourth_sum ht pos hJ tag cap row
  have lower := le_congr (total_scaled _ _ _ _ _ _) (.eqRefl _) (portion_le_sum dom out)
  apply Common.mul_cancel_le hc
  exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_left A lower) upper)

#print axioms total_scaled
#print axioms bound

end Family
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
