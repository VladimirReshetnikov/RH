import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAddressLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFit

/-! The two address tables are selected by the same pivot
history. The error in any selected entry is therefore just the
error at one of the original addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open SpreadColumnBasis (lifted subst_lifted primary_column secondary_column lifted_primary lifted_secondary)
open TerminalCrossStack (subst_adjust)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (W P P' Z Z' d i c k G X A B v m s r E R : PTm n)

theorem paired_entry (t j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (f : Γ ⊢[PRAAx] fits true (addressTable W P' d i c k m G X m)
      (addressTable W P d i c k m G X m) (k*c) m E R)
    (g : Γ ⊢[PRAAx] fits true (addressTable W Z' d i c k s G X zero)
      (addressTable W Z d i c k s G X zero) (k*c) s E R)
    (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v) :
    let L := fun T U => addressTable W (lifted A B T U c v m s) d i c k v G X r
    Γ ⊢[PRAAx] distanceBounded (point (cell (L P' Z') t j)) (cell (L P Z) t j) E R := by
  intro L
  ipra_cases (lt_or_le j r) as [early,late] with [ht,hj,h,e,f,g]
  · have first := lt_congr (.eqRefl _) e early
    have pos := primary_column A B v m s j h first
    have read (T U : PTm n) :=
      let addr := lifted_primary A B T U c v m s _ j h (class_lt ht) first
      (primary_address W (lifted A B T U c v m s) d i c k v G X r t j _ ht hj early addr).eqTrans
        (primary_address W T d i c k m G X m t _ _ ht pos pos (.eqRefl _)).eqSymm
    exact distance_congr (point_congr (read P' Z').eqSymm) (read P Z).eqSymm
      (.eqRefl _) (.eqRefl _) (fit_at true f ht pos)
  · have last := le_congr e (.eqRefl _) late
    have pos := (secondary_column A B v m s j h last hj).andE₂
    have read (T U : PTm n) :=
      let addr := lifted_secondary A B T U c v m s _ j h (class_lt ht) last hj
      (extra_address W (lifted A B T U c v m s) d i c k v G X r t j _ ht hj late addr).eqTrans
        (extra_address W U d i c k s G X zero t _ _ ht pos (zero_le _) (.eqRefl _)).eqSymm
    exact distance_congr (point_congr (read P' Z').eqSymm) (read P Z).eqSymm
      (.eqRefl _) (.eqRefl _) (fit_at true g ht pos)

theorem paired_lift
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (f : Γ ⊢[PRAAx] fits true (addressTable W P' d i c k m G X m)
      (addressTable W P d i c k m G X m) (k*c) m E R)
    (g : Γ ⊢[PRAAx] fits true (addressTable W Z' d i c k s G X zero)
      (addressTable W Z d i c k s G X zero) (k*c) s E R) :
    let L := fun T U => addressTable W (lifted A B T U c v m s) d i c k v G X r
    Γ ⊢[PRAAx] fits true (L P' Z') (L P Z) (k*c) v E R := by
  dsimp only
  unfold fits fitRow
  ipra_enter [ht,hj] with [h,e,f,g] using [subst_rank,subst_transpose,subst_fits,subst_adjust,
    subst_addressTable,subst_lifted,subst_cell]
  exact paired_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h e f g ht hj

#print axioms paired_entry
#print axioms paired_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
