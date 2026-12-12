import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeComparison

/-! Measure the total squared error in a character table.
Double the error before applying the two squared norm bounds.
This keeps the real excess allowance equal to one. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)
open SpreadGramError (mixed_at principal_of_lists)
open SpreadClassMass (pay price subst_price add_prices)
open GaussianRationalConjugation (point_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalHorner (qadd_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def doubleError (Y V : PTm 2) : PTm 2 :=
  qmul (naturalPoint two) (qsub (inst2 Y (var 0) (fstT (var 1))) (inst2 V (var 0) (sndT (var 1))))

theorem double_at (Y V : PTm 2) (i y v : PTm n) :
    Γ ⊢[PRAAx] inst2 (doubleError Y V) i (pairT y v) ≐
      qmul (naturalPoint two) (qsub (inst2 Y i y) (inst2 V i v)) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT y v] (doubleError Y V) ≐ _
  simp only [doubleError,subst_qmul,subst_qsub,subst_naturalPoint,subst_inst2,subst_fstT,
    subst_sndT,two,one,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine qmul_congr (.eqRefl _) (sub_congr ?_ ?_)
  · exact congrInst2 Y (.eqRefl _) (fst_pair y v)
  · exact congrInst2 V (.eqRefl _) (snd_pair y v)

theorem double_pair (X Y V : PTm 2) (G x y v : PTm n) :
    Γ ⊢[PRAAx] SpreadGramError.inner X (doubleError Y V) G x (pairT y v) ≐
      qmul (naturalPoint two)
        (qsub (SpreadGramError.inner X Y G x y) (SpreadGramError.inner X V G x v)) := by
  unfold SpreadGramError.inner
  ipra_qsum_congr [_hi] using [subst_naturalPoint]
  ipra_rw [mixed_at X (doubleError Y V),mixed_at X Y,mixed_at X V,double_at]
    using [subst_qmul,subst_qsub]
  ipra_gauss_eq

private theorem combine_trace (x : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint one)
      (qadd (qmul (naturalPoint two) x) (point (qmul (naturalPoint two) x))) ≐
      qmul (naturalPoint two) (qadd x (point x)) := by
  unfold naturalPoint
  ipra_gauss_eq

theorem excess_of_square (X Y V : PTm 2) (G x y v : PTm n)
    (cap : Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (SpreadGramError.inner X X G x x))) :
    let E := doubleError Y V
    let e := pairT y v
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (SpreadGramError.inner E E G e e))) →
    (Γ ⊢[PRAAx] excess (SpreadGramError.inner X Y G x y) (SpreadGramError.inner X V G x v)) := by
  intro E e err
  let z := qsub (SpreadGramError.inner X Y G x y) (SpreadGramError.inner X V G x v)
  have h := double_pair (Γ := Γ) X Y V G x y v
  have k := (SpreadClassPairing.reverse (Γ := Γ) X E G x e).eqSymm.eqTrans (point_congr h)
  refine pay two two (qadd z (point z)) (two*two) Common.one_le_two (qadd_canonical _ _) ?_ (le_refl _)
  exact principal_of_lists X E G x e two two two two one _ cap err (by ipra_le!)
    ((qmul_congr (.eqRefl _) (qadd_congr h k)).eqTrans (combine_trace z))

#print axioms double_pair
#print axioms excess_of_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
