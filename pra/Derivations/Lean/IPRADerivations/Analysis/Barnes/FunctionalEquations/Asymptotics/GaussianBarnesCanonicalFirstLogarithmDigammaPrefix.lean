import IPRADerivations.Analysis.Barnes.Logarithms.PositiveAxis.FirstDerivative.Cofinal.GaussianBarnesCanonicalPositiveFirstLogarithm
import IPRADerivations.Analysis.Barnes.Logarithms.PositiveAxis.ThirdDerivative.FiniteDerivatives.GaussianBarnesCanonicalThirdDerivativePositiveMargin
import IPRADerivations.Analysis.Gamma.Digamma.Series.GaussianGammaDigammaSeriesTerms
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The literal first Barnes logarithmic rows are scaled digamma rows

For positive `A/B`, let `x=(A-B)/B`. The original derivative row at
`k=i+1` equals `x*(1/k - B/(A+i*B))` at exact encoded rational
arithmetic. This includes the kept rows and gives equality of the
original full derivative prefix with the scaled literal digamma prefix.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFirstLogarithmDigammaPrefix

open_ipra
open GaussianBarnesCanonicalThirdLogarithmRows (center shiftedNumerator shifted_positive base_at)
open GaussianBarnesCanonicalDerivativeRow (value)
open GaussianBarnesCanonicalFactor (base)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaDigammaSeriesTerms (termBody partialSum)
open GaussianRationalFiniteSum (multiplyBody termsEqual)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalReciprocal (reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (A B : PTm n) : PTm n := ofGaussian (center A B) B

@[simp] theorem subst_coordinate {m : ℕ} (σ : Fin n → PTm m) (A B : PTm n) :
    Syn.subst σ (coordinate A B) = coordinate (Syn.subst σ A) (Syn.subst σ B) := by
  simp [coordinate]

theorem reciprocal_base (A B i : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] reciprocal (base (center A B) B (succ i)) ≐ radiusPoint (B*succ i) (shiftedNumerator A B i) :=
  (GaussianNameReciprocal.reciprocal_congr (base_at A B i hB)).eqTrans
    (by ipra_gauss_eq with [shifted_positive A B i hA])

theorem original_row (A B i : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] value (center A B) B (succ i) ≐
      qmul (coordinate A B) (inst2 termBody i (pairT A B)) := by
  ipra_gauss_eq with
    [reciprocal_base A B i hA hB, shifted_positive A B i hA,
      GaussianGammaDigammaSeriesTerms.term_at A B i,
      GaussianGammaDigammaStep.unit_step_value (succ i) (zero_lt_succ i)]
    using [shiftedNumerator, GaussianGammaDigammaFiniteSum.index]

private theorem prefix_row (A B i : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inst2 GaussianBarnesCanonicalDerivativeTail.body i
        (GaussianBarnesCanonicalDerivativeTail.data (center A B) B zero) ≐
      inst2 (multiplyBody termBody) i (pairT (coordinate A B) (pairT A B)) := by
  have head := GaussianBarnesCanonicalDerivativeTail.body_at (Γ := Γ) (center A B) B zero i
  have same : Γ ⊢[PRAAx] value (center A B) B (succ (zero+i)) ≐ value (center A B) B (succ i) := by
    ipra_congr (value (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl _, .eqRefl _, congrSucc (zero_add i)] using [GaussianBarnesCanonicalDerivativeRow.subst_value]
  have weighted := GaussianRationalFiniteSum.multiply_body_at (Γ := Γ) termBody (coordinate A B) i (pairT A B)
  exact head.eqTrans (same.eqTrans ((original_row A B i hA hB).eqTrans weighted.eqSymm))

theorem original_prefix (A B M : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] GaussianBarnesCanonicalDerivativeTail.value (center A B) B zero M ≐
      qmul (coordinate A B) (partialSum A B M) := by
  let body := GaussianBarnesCanonicalDerivativeTail.body
  let c := coordinate A B
  let x := GaussianBarnesCanonicalDerivativeTail.data (center A B) B zero
  let y := pairT A B
  have rows : Γ ⊢[PRAAx] termsEqual body (multiplyBody termBody) M x (pairT c y) := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let B' := Syn.shift B
    let i : PTm (n+1) := var 0
    have hA' : (Γ.map Fm.shift) ⊢[PRAAx] le one A' := by simpa [Fm.shift,Syn.shift,A',one] using hA.shift
    have hB' : (Γ.map Fm.shift) ⊢[PRAAx] le one B' := by simpa [Fm.shift,Syn.shift,B',one] using hB.shift
    simpa only [Syn.shift,body,c,x,y,i,A',B',subst_coordinate,subst_pairT,
      GaussianBarnesCanonicalDerivativeTail.subst_data,GaussianBarnesCanonicalThirdLogarithmRows.subst_center,
      ConciseIPRA.PTm.subst_zero] using
      (prefix_row (Γ := lt i (Syn.shift M) :: Γ.map Fm.shift) A' B' i hA'.wk hB'.wk)
  exact (GaussianRationalFiniteSum.sum_congr_bounded body (multiplyBody termBody) M x (pairT c y) rows).eqTrans
    (GaussianRationalFiniteSum.sum_multiply termBody c M y)

theorem actual_Barnes_first_logarithm_digamma_prefix_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (let A := var 0; let B := var 1; let M := var 2
     (le one A ⋏ le one B) ⟶ GaussianBarnesCanonicalDerivativeTail.value (center A B) B zero M ≐
       qmul (coordinate A B) (partialSum A B M)) :=
  closeUniv 3 (.impI (original_prefix _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFirstLogarithmDigammaPrefix
