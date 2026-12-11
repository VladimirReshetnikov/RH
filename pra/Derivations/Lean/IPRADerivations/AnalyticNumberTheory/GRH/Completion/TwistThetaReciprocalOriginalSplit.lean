import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalOriginalPolynomial

/-! Exact splitting of the original finite Mellin samples at an
arbitrary right endpoint. The stored polynomial and native integral
read the same first rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianAffineExponentialFold (valueBody valueData value_at rowValue polynomial_fold_evaluation)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaLeftMellinFineCells (powerPrecision)
open TwistThetaLeftMellinPolynomialGrid (polynomialBody polynomialData subst_polynomialData)
open TwistThetaMellinFrozenPower (cutoff subst_cutoff)
open TwistThetaReciprocalOriginalRows (originalBody originalData original_at subst_originalData unitSample subst_unitSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Splitting the native sum preserves the literal samples, including
both independent precision parameters. -/
theorem original_split (f : PTm 2) (A L N prime V k p x z Hpow T w B : PTm n) :
    let F := originalBody f
    let data := originalData N prime zero V k p x z Hpow T w B
    let tail := originalData N prime A V k p x z Hpow T w B
    Γ ⊢[PRAAx] sum F (A+L) data ≐ qadd (sum F A data) (sum F L tail) := by
  intro F data tail
  have reindex : Γ ⊢[PRAAx] sum (offB F) L (pairT A data) ≐ sum F L tail := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    ipra_enter [_hi] using [data, tail, subst_originalData]
    let sh (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    let s := powerPrecision (sh T) (sh Hpow)
    have b : Δ ⊢[PRAAx] succ zero+(sh A+i) ≐ succ (sh A)+i := by ipra_ring
    have eqRow : Δ ⊢[PRAAx] unitSample f (sh N) (sh prime) (succ zero+(sh A+i)) (sh V) (sh k)
        (sh p) (sh x) (sh z) s (sh w) (sh B) ≐
        unitSample f (sh N) (sh prime) (succ (sh A)+i) (sh V) (sh k) (sh p) (sh x) (sh z) s (sh w) (sh B) := by
      ipra_congr (unitSample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
        (var 7) (var 8) (var 9) (var 10) : PTm 11)
        with [.eqRefl _, .eqRefl _, b, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _,
          .eqRefl _, .eqRefl _, .eqRefl _] using [subst_unitSample]
    exact (inst2_offB_pair F i (sh A) _).eqTrans
      ((original_at f (sh A+i) (sh N) (sh prime) zero (sh V) (sh k) (sh p) (sh x) (sh z) (sh Hpow)
        (sh T) (sh w) (sh B)).eqTrans
        (eqRow.eqTrans (original_at f i (sh N) (sh prime) (sh A) (sh V) (sh k) (sh p) (sh x) (sh z)
          (sh Hpow) (sh T) (sh w) (sh B)).eqSymm))
  exact (GaussianRationalMatrixFiniteSums.sum_split F A L data).eqTrans (qadd_congr (.eqRefl _) reindex)

/-- A stored slice starting at zero reads the same polynomial prefix. -/
theorem zero_slice_evaluation (f : PTm 2) (L N prime V k p x z M E r point : PTm n) :
    Γ ⊢[PRAAx] evaluate (originPolynomialSlice f zero L N prime V k p x z M E r) point ≐
      evaluate (originPolynomial f L N prime V k p x z M E r) point := by
  let F := polynomialBody f
  let d := polynomialData N prime one V one k p x z M E r
  let c := cutoff M E r
  refine (polynomial_fold_evaluation (offB F) c L (pairT zero d) point).eqTrans
    (?_ : Γ ⊢[PRAAx] sum (valueBody (offB F)) L (valueData c (pairT zero d) point) ≐ _)
  refine Prf.eqTrans ?_ (polynomial_fold_evaluation F c L d point).eqSymm
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [d, c, GaussianAffineExponentialFold.subst_valueData, subst_polynomialData, subst_cutoff]
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh L) :: Γ.map Fm.shift
  let e := polynomialData (sh N) (sh prime) one (sh V) one (sh k) (sh p) (sh x) (sh z) (sh M) (sh E) (sh r)
  let b := cutoff (sh M) (sh E) (sh r)
  have row := (inst2_offB_pair (Γ := Δ) F i zero e).eqTrans
    (congrInst2 F (zero_add i) (.eqRefl e))
  have read : Δ ⊢[PRAAx] rowValue b (inst2 (offB F) i (pairT zero e)) (sh point) ≐
      rowValue b (inst2 F i e) (sh point) := by
    ipra_congr (rowValue (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _, row, .eqRefl _]
  exact (value_at (offB F) b (pairT zero e) (sh point) i).eqTrans
    (read.eqTrans (value_at F b e (sh point) i).eqSymm)

#print axioms original_split
#print axioms zero_slice_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalOriginalSplit
