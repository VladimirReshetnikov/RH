import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalWeightSum

/-! # Cancellation of the computed test on every proper radical

The field hypothesis lets us read both translations as permutations.
The conclusion quantifies over all widths, translates, and rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 30200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat_at)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (matEq_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d b g x : PTm n}

def cancelsRows (q d W b g : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    rationalEq (translateSum (Syn.shift q) (Syn.shift d) (Syn.shift b) (Syn.shift g)
      (var 0) (Syn.shift W)) scalarZero)

def cancelsTranslates (q d W b : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    cancelsRows (Syn.shift q) (Syn.shift d) (Syn.shift W) (Syn.shift b) (var 0))

def cancelsRadicals (q d W : PTm n) :=
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift d) ⟶
    cancelsTranslates (Syn.shift q) (Syn.shift d) (Syn.shift W) (var 0))

ipra_subst cancelsRows [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_rationalEq,
  subst_translateSum,subst_scalarZero]
ipra_subst cancelsTranslates [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_cancelsRows]
ipra_subst cancelsRadicals [Syn.shift_subst,Syn.subst_shift,subst_cancelsTranslates]

theorem radicalTest.sum_zero (H : PTm n) (hf : Γ ⊢[PRAAx] field q d)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q d one)) (hx : Γ ⊢[PRAAx] lt x (Tuple.total q d one)) :
    Γ ⊢[PRAAx] rationalEq (translateSum q d b g x (radicalTest q d H)) scalarZero :=
  ipra_chain rationalEq_trans [
    rationalEq_symm (translateSum_at _ hf (le_of_lt hb) hg hx),
    matEq_at (radicalTest.translate H hl hb hg) hx (le_refl one),
    rationalEq_of_eq (zeroMat_at _ _ _ _ hx (le_refl one))]

theorem radicalTest.cancels (H : PTm n) (hf : Γ ⊢[PRAAx] field q d) :
    Γ ⊢[PRAAx] cancelsRadicals q d (radicalTest q d H) := by
  unfold cancelsRadicals cancelsTranslates cancelsRows
  ipra_enter [hl,hb,hg,hx] with [hf] using [subst_field,Tuple.subst_total,subst_rationalEq,
    subst_translateSum,subst_radicalTest,subst_scalarZero]
  exact radicalTest.sum_zero _ hf hl hb hg hx

#print axioms radicalTest.sum_zero
#print axioms radicalTest.cancels

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
