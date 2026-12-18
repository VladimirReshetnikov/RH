import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralColumns

/-! # Match a pivoted column to its original integral column after reflection -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadColumnBasis (lifted subst_lifted secondary subst_secondary secondary_column lifted_secondary)
open SpreadColumnBasis.Short (corresponds)
open SpreadNeighborRepeatedColumns (copies subst_copies)
open TerminalGeneratorReference (referenceClasses subst_referenceClasses)
open TerminalReferenceGram (coordinates subst_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {W D Q L N d i c k G X A B P v m C s r : PTm n}

theorem dictionary_cell {j t : PTm n}
    (labels : Γ ⊢[PRAAx] literalLabels W D L N d i)
    (tail : Γ ⊢[PRAAx] dictionaryTail W D
      (lifted A B P (book L (copies C k s c) k G c (s*c)) c v m (s*c)) Q c k v G r)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    let H := copies C k s c
    Γ ⊢[PRAAx] cell (addressTable W Q d i c k v G X r) t j ≐
      recode (cell H t (secondary A B v m (s*c) j)) := by
  intro H
  let Z := book L H k G c (s*c)
  have last := le_congr e (.eqRefl _) late
  have pos := (secondary_column A B v m (s*c) j h last hj).andE₂
  have addr := lifted_secondary A B P Z c v m (s*c) _ j h (class_lt ht) last hj
  refine (tail_entry X tail late hj ht).eqTrans ?_
  ipra_rw [addr] using [TerminalGeneratorCoordinate.subst_direct,subst_direct]
  exact dictionary_book labels hn hg ht pos (fits_at fit ht pos)

theorem dictionary_match (X : PTm n) {j : PTm n}
    (labels : Γ ⊢[PRAAx] literalLabels W D L N d i)
    (tail : Γ ⊢[PRAAx] dictionaryTail W D
      (lifted A B P (book L (copies C k s c) k G c (s*c)) c v m (s*c)) Q c k v G r)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let T := referenceClasses (family W Q c k v G X r) d i c k v G X r
    Γ ⊢[PRAAx] corresponds T C c k v s j (secondary A B v m (s*c) j) := by
  dsimp only
  ipra_enter [ht] with [labels,tail,hn,hg,fit,h,e,late,hj] using [subst_fitsBook,subst_rank,subst_transpose,
    subst_secondary,subst_cell,subst_copies,subst_recode,subst_coordinates,subst_referenceClasses,
    subst_family,subst_literalLabels,subst_dictionaryTail,subst_book,subst_lifted]
  exact dictionary_cell labels tail hn hg fit h e late hj ht

#print axioms dictionary_cell
#print axioms dictionary_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
