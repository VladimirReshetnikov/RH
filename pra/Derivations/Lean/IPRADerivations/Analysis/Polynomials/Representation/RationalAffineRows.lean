import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRowsIntegerCompanion
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # Affine combinations of rational coefficient rows -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_congr embed_add embed_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (G H A i : PTm n) :=
  add (entry (entry G i) zero) (multiply A (entry (entry H i) zero))

def scalarRow (u : PTm n) := sequence (var 1) one u
def scalarBody : PTm 2 :=
  scalarRow (scalar (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def affineRows (G H A m : PTm n) := sequence scalarBody m (pairT G (pairT H A))

ipra_subst scalar
ipra_subst scalarRow
ipra_subst affineRows

private theorem entry_row (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (affineRows G H A m) i ≐ scalarRow (scalar G H A i) := by
  refine (sequence_decode scalarBody hi).eqTrans ?_
  ipra_eval [scalarBody,subst_scalarRow,subst_scalar]

theorem affine_entry (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (entry (affineRows G H A m) i) zero ≐ scalar G H A i := by
  refine (entry_congr (entry_row G H A m i hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := scalar G H A i) (Common.one_le_succ zero))

theorem affine_shape (G H A m : PTm n) : Γ ⊢[PRAAx] rowShape (affineRows G H A m) m zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_affineRows,subst_length,subst_entry]
  ipra_scope i sh Δ
  exact (congrFst (entry_row (sh G) (sh H) (sh A) (sh m) i hi)).eqTrans (sequence_length _ _ _)

theorem affine_embed (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (cell (affineRows G H A m) i zero) ≐
      qadd (embed (cell G i zero)) (qmul (embed A) (embed (cell H i zero))) :=
  (embed_congr (affine_entry G H A m i hi)).eqTrans
    ((embed_add _ _).eqTrans (qadd_congr (.eqRefl _) (embed_multiply _ _)))

#print axioms affine_entry
#print axioms affine_shape
#print axioms affine_embed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open CyclotomicRowsIntegerScalars (integerEntries integer_entry_at denominator_congr integer_add integer_multiply)
open CyclotomicRowsIntegerCompanion (integerRows integer_row_at)
open TerminalVacuumCyclotomicAffineRows (affineRows affine_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_affine (G H A m : PTm n)
    (g : Γ ⊢[PRAAx] integerRows G m zero) (h : Γ ⊢[PRAAx] integerRows H m zero)
    (a : Γ ⊢[PRAAx] denominatorOf A ≐ one) :
    Γ ⊢[PRAAx] integerRows (affineRows G H A m) m zero := by
  unfold integerRows integerEntries
  ipra_enter [hi,hj] with [g,h,a]
  have z := le_antisymm (Order.le_of_lt_succ hj) (zero_le _)
  ipra_rw [z] using [subst_entry,subst_denominatorOf]
  exact (denominator_congr (affine_entry _ _ _ _ _ hi)).eqTrans
    (integer_add _ _ (integer_entry_at _ _ _ (integer_row_at _ _ _ _ g hi) (le_refl _))
      (integer_multiply _ _ a (integer_entry_at _ _ _ (integer_row_at _ _ _ _ h hi) (le_refl _))))

#print axioms integral_affine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborOrderEvaluation
