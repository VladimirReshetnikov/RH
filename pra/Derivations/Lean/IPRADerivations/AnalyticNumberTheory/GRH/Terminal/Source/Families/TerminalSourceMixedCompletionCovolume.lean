import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramMixedHadamard
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardReal
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm

/-! # The mixed bound on the original stacked filling rows

Apply the two-cap Hadamard inequality directly to the squared norms
computed from the original Weyl coordinates. The determinant is the
real nonnegative determinant of the full completed family.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceMixedCompletionCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticBounds (natCode)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalGaussianEmbedding (embed)
open RationalScalarPowerGaussianEmbedding (power)
open TerminalRowGramDiagonal (subst_diagonalValue)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns mixed_weighted_gram_hadamard)
open TerminalRowGramPivotOrder (determinantValue)
open TerminalRowWeightedGram (weightedGram)
open TerminalSourceShortNorm (stackedRows subst_stackedRows sourceShortNorm subst_sourceShortNorm source_short_norm_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def cohortNormCaps (F X c b N k r L M : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶
      rationalLE (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
        (Syn.shift N) (Syn.shift k) (var 0)) (Syn.shift L)) ⋏
     (le (Syn.shift r) (var 0) ⟶
      rationalLE (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
        (Syn.shift N) (Syn.shift k) (var 0)) (Syn.shift M))))

ipra_subst cohortNormCaps [subst_lt, subst_le, subst_rationalLE, subst_sourceShortNorm,
  Syn.subst_shift, Syn.shift_subst]

private theorem cohort_at (F X c b N k r L M i : PTm n)
    (h : Γ ⊢[PRAAx] cohortNormCaps F X c b N k r L M) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] (lt i r ⟶ rationalLE (sourceShortNorm F X c b N k i) L) ⋏
      (le r i ⟶ rationalLE (sourceShortNorm F X c b N k i) M) := by
  have bounds : Γ ⊢[PRAAx] lt i k ⟶
      ((lt i r ⟶ rationalLE (sourceShortNorm F X c b N k i) L) ⋏
       (le r i ⟶ rationalLE (sourceShortNorm F X c b N k i) M)) := by
    ipra_simpa_inst [cohortNormCaps, subst_lt, subst_le, Fm.subst_imp, Fm.subst_and,
      subst_rationalLE, subst_sourceShortNorm] using h.allE i
  exact bounds.impE hi

private theorem observed_cohort_caps (F X c b N k r L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] cohortNormCaps F X c b N k r L M) :
    let Y := stackedRows F X c b N k
    Γ ⊢[PRAAx] shortColumns unitWeight Y (b*c) r zero L ⋏ auxiliaryColumns unitWeight Y (b*c) k r zero M := by
  intro Y
  let sh (t : PTm n) := Syn.shift t
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  have hs : Δ ⊢[PRAAx] cohortNormCaps (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh r) (sh L) (sh M) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_cohortNormCaps] using h.shift
  have observe (Θ : List (Fm PTm (n+1))) (hB : Θ ⊢[PRAAx] le one (sh b)) (hi : Θ ⊢[PRAAx] lt i (sh k)) :=
    source_short_norm_at (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) i hB hi
  refine .andI (.allI (.impI ?_)) (.allI (.impI (.impI ?_)))
  · let Θ := lt i (sh r) :: Δ
    have hk : Θ ⊢[PRAAx] lt i (sh k) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hr).wk
    have row := (cohort_at _ _ _ _ _ _ _ _ _ i hs.wk hk).andE₁.impE Prf.hyp0
    simpa only [Θ, Δ, i, Y, sh, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_zero] using
      rationalLE_congr (observe Θ (Order.shift_one_le hb).wk hk) (.eqRefl _) row
  · let Θ := le (sh r) i :: lt i (sh k) :: Δ
    have hk : Θ ⊢[PRAAx] lt i (sh k) := Prf.hyp1
    have row := (cohort_at _ _ _ _ _ _ _ _ _ i hs.wk.wk hk).andE₂.impE Prf.hyp0
    simpa only [Θ, Δ, i, Y, sh, Syn.shift, subst_stackedRows, PTm.subst_mul, PTm.subst_zero] using
      rationalLE_congr (observe Θ (Order.shift_one_le hb).wk.wk hk) (.eqRefl _) row

/-- The actual full squared covolume of the short forms and their
auxiliary completion retains the two original class-summed caps. -/
theorem source_completion_mixed_covolume (F X c b N k r L M : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hL : Γ ⊢[PRAAx] sign L) (hM : Γ ⊢[PRAAx] sign M)
    (h : Γ ⊢[PRAAx] cohortNormCaps F X c b N k r L M) :
    let Y := stackedRows F X c b N k
    let V := determinantValue unitWeight Y (b*c) k zero
    Γ ⊢[PRAAx] (scalarDet (weightedGram unitWeight Y (b*c) k zero) k ≐ embed V) ⋏
      (rationalLE (natCode zero) V ⋏ rationalLE V (RationalArithmetic.multiply (power L r) (power M (monus k r)))) := by
  intro Y V
  have caps := observed_cohort_caps F X c b N k r L M hb hr h
  have det := weighted_gram_real_nonnegative unitWeight Y (b*c) k zero (positive_product b c hb hc)
  exact .andI det.andE₁ (.andI det.andE₂ (mixed_weighted_gram_hadamard unitWeight Y (b*c) k r zero L M
    hr hL hM caps.andE₁ caps.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceMixedCompletionCovolume
