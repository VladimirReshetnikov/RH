import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAddressLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteralTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortDiagonal

/-! Read the actual supplemental column of a pivoted sample directly from its literal program. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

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

variable (F L N u d i c k G X A B P v m C s r : PTm n)

theorem supplemental_entry (j t : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    let W := pool F d (library L d N) u
    let H := copies C k s c
    let Z := book L H k G c (s*c)
    let U := lifted A B P Z c v m (s*c)
    Γ ⊢[PRAAx] cell (addressTable W U d i c k v G X r) t j ≐
      recode (cell H t (secondary A B v m (s*c) j)) := by
  intro W H Z U
  have last := le_congr e (.eqRefl _) late
  have pos := (secondary_column A B v m (s*c) j h last hj).andE₂
  have addr := lifted_secondary A B P Z c v m (s*c) _ j h (class_lt ht) last hj
  have a := extra_address W U d i c k v G X r t j _ ht hj late addr
  have b := extra_address W Z d i c k (s*c) G X zero t _ _ ht pos (zero_le _) (.eqRefl _)
  exact (a.eqTrans b.eqSymm).eqTrans
    (book_entry F d L N u i H k G c (s*c) X t _ hi hn hg ht pos (fits_at fit ht pos))

theorem supplemental_match (j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (fit : Γ ⊢[PRAAx] fitsBook (copies C k s c) (k*c) (s*c) N)
    (h : Γ ⊢[PRAAx] rank (transpose B v (s*c)) (s*c) v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let W := pool F d (library L d N) u
    let Z := book L (copies C k s c) k G c (s*c)
    let U := lifted A B P Z c v m (s*c)
    let T := referenceClasses (family W U c k v G X r) d i c k v G X r
    Γ ⊢[PRAAx] corresponds T C c k v s j (secondary A B v m (s*c) j) := by
  dsimp only
  ipra_enter [ht] with [hi,hn,hg,fit,h,e,late,hj] using [subst_fitsBook,subst_rank,subst_transpose,
    subst_secondary,subst_cell,subst_copies,subst_recode,subst_coordinates,subst_referenceClasses,
    subst_family,subst_pool,subst_library,subst_book,subst_lifted]
  exact supplemental_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hn hg fit h e late hj ht

#print axioms supplemental_entry
#print axioms supplemental_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
