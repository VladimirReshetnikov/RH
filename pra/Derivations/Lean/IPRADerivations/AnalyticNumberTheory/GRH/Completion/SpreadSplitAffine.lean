import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFourier
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction

/-! Evaluate the conjugation program on the index of I+A.
The Fourier hypothesis is needed at the conjugated input,
which need not lie in the original support. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (natScale natScale_multiply natScale_product natScale_congr)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadClassMass (unitPhase move entry table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def affineRank (p N s a : PTm n) := groupRank p N s (affine p N s a)

ipra_subst affineRank

theorem move_affine (p N s a g y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s (affine p N s a))
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) :
    let r := groupWord p N s g
    let b := twoSided p N s r (reciprocal p N s r) a
    Γ ⊢[PRAAx] move conjugate g (affineRank p N s a) (parameters p N s) y ≐
      affineRank p N s b := by
  intro r b
  have h := word_belongs _ _ _ _ f hg
  have v := (word_rank _ _ _ _ f ha).andE₂
  refine (run _ _ _ _ _ _ _ _ (conjugate_program p N s g y)).eqTrans (rank_congr _ _ _ ?_)
  exact (change_congr _ _ _ (.eqRefl r) (.eqRefl _) v).eqTrans (affine_change _ _ _ _ _ f h)

theorem entry_comparison (X Y : PTm 2) (p N s a g u H z y : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s (affine p N s a))
    (hg : Γ ⊢[PRAAx] lt g (survivors p N s)) (hu : Γ ⊢[PRAAx] lt u p) :
    let G := survivors p N s
    let r := groupWord p N s g
    let b := twoSided p N s r (reciprocal p N s r) a
    let i := affineRank p N s a
    let t := table G (parameters p N s) y
    (Γ ⊢[PRAAx] inst2 Y i y ≐ unitPhase p zero u) →
    (Γ ⊢[PRAAx] fourier X p N s b H z ≐ natScale H (inst2 Y (affineRank p N s b) y)) →
    (Γ ⊢[PRAAx] comparisonSum X p N s a r u H z ≐
      natScale (pred p * H) (inst3 (entry Y conjugate) g i t)) := by
  intro G r b i t phase avg
  have v := move_affine p N s a g y f ha hg
  have read := SpreadClassMass.entry_at (Γ := Γ) Y conjugate g i G (parameters p N s) y
  have observed := read.eqTrans (qmul_congr (.eqRefl _) (congrInst2 Y v (.eqRefl y)))
  have left := qmul_congr (point_congr phase.eqSymm) avg
  have scaled := natScale_product (Γ := Γ) H
    (GaussianRationalConjugation.point (inst2 Y i y)) (inst2 Y (affineRank p N s b) y)
  have right := scaled.eqTrans (natScale_congr (.eqRefl H) observed.eqSymm)
  exact (comparison_total X p N s a r u H z f hu).eqTrans
    ((natScale_congr (.eqRefl (pred p)) (left.eqTrans right)).eqTrans
      (natScale_multiply (pred p) H (inst3 (entry Y conjugate) g i t)))

#print axioms move_affine
#print axioms entry_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
