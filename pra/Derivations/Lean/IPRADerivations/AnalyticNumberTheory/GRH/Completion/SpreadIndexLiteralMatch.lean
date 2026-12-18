import IPRADerivations.Analysis.LinearAlgebra.Matrices.ColumnDictionary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralColumns

/-! # Match a reindexed column to its original integral column after reflection -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open ColumnDictionary (equalColumn subst_equalColumn)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadColumnBasis.Short (corresponds)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open TerminalGeneratorReference (referenceClasses subst_referenceClasses)
open TerminalReferenceGram (coordinates subst_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {W D Q L N d i c k G X P v C s r a : PTm n}

theorem dictionary_cell {j t : PTm n}
    (labels : Γ ⊢[PRAAx] literalLabels W D L N d i)
    (tail : Γ ⊢[PRAAx] dictionaryTail W D P Q c k v G r)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (pos : Γ ⊢[PRAAx] lt a (s*c))
    (matchCol : Γ ⊢[PRAAx] equalColumn P (book L (copies C k s c) k G c (s*c)) c j a)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    let H := copies C k s c
    Γ ⊢[PRAAx] cell (addressTable W Q d i c k v G X r) t j ≐
      recode (cell H t a) := by
  intro H
  have addr := ColumnDictionary.read matchCol (class_lt ht)
  refine (tail_entry X tail late hj ht).eqTrans ?_
  ipra_rw [addr] using [TerminalGeneratorCoordinate.subst_direct,subst_direct]
  exact dictionary_book labels hn hg ht pos (fits_at fit ht pos)

theorem dictionary_match (X : PTm n) {j : PTm n}
    (labels : Γ ⊢[PRAAx] literalLabels W D L N d i)
    (tail : Γ ⊢[PRAAx] dictionaryTail W D P Q c k v G r)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (pos : Γ ⊢[PRAAx] lt a (s*c))
    (matchCol : Γ ⊢[PRAAx] equalColumn P (book L (copies C k s c) k G c (s*c)) c j a)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let T := referenceClasses (family W Q c k v G X r) d i c k v G X r
    Γ ⊢[PRAAx] corresponds T C c k v s j a := by
  dsimp only
  ipra_enter [ht] with [labels,tail,hn,hg,fit,pos,matchCol,late,hj] using [subst_fitsBook,
    subst_equalColumn,subst_cell,subst_copies,subst_recode,subst_coordinates,subst_referenceClasses,
    subst_family,subst_literalLabels,subst_dictionaryTail,subst_book]
  exact dictionary_cell labels tail hn hg fit pos matchCol late hj ht

#print axioms dictionary_cell
#print axioms dictionary_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
