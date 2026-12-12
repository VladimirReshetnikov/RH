import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainDirectionCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ModArith

/-! Verify disjointness of the two original places masks at the encoded
conductor labels. The class-one fibre and the sparse class-minus-one
list use different masks even when they share the same place code. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDisjointPlaces

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalGainPlaceMembership (distinct exact_count visit_at)
open TerminalGainSelectedCount (members)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (classOneMask unitMask)
open private visit from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem different (q a b : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q)
    (negClass : Γ ⊢[PRAAx] rem (a+one) q ≐ zero)
    (posClass : Γ ⊢[PRAAx] rem b q ≐ rem one q) : Γ ⊢[PRAAx] neg (a ≐ b) := by
  ipra_enter [equal] with [hq,negClass,posClass]
  have pos := Common.pos_of_two_le (le_of_lt hq)
  have ar := congrAp2 remF equal (.eqRefl q)
  have h := rem_add_congr pos (ar.eqTrans posClass) (.eqRefl (rem one q))
  have remTwo : _ ⊢[PRAAx] rem (one+one) q ≐ two :=
    (congrAp2 remF (by ipra_ring) (.eqRefl q)).eqTrans (Division.div_mod_of_lt pos hq).andE₂
  have eq := negClass.eqSymm.eqTrans (h.eqTrans remTwo)
  have bad := le_congr (.eqRefl _) eq.eqSymm (le_refl two)
  exact lt_zero_absurd _ bad

/-- None of the original sparse list entries can mark a place in class one. -/
theorem selected_zero_in_class_one (q Q places τ : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q) (classOne : Γ ⊢[PRAAx] rem τ q ≐ rem one q)
    (noDup : Γ ⊢[PRAAx] distinct places) (hList : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] selected places τ ≐ zero := by
  refine (exact_count places τ noDup).eqSymm.eqTrans
    (sum_zero_of_bounded visit (pairT places τ) (length places) ?_)
  ipra_enter [inside] with [hq,classOne] using [length,subst_ap1,subst_ap2]
  ipra_scope i sh Δ shifting [places,q,Q,τ]
  have entryClass := (hList.allOpen.wk.impE inside).andE₂.andE₂
  exact (visit_at places' τ' i).eqTrans (eqb_of_ne (different q' (entry places' i) τ' hq entryClass classOne))

/-- A unit is counted at most once between the class-one and sparse masks. -/
theorem masks_le_unit (q Q places τ : PTm n) (hq : Γ ⊢[PRAAx] le (num 3) q)
    (noDup : Γ ⊢[PRAAx] distinct places) (hList : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] le ((unitMask Q τ*classOneMask q τ)+(unitMask Q τ*selected places τ)) (unitMask Q τ) := by
  let U := unitMask Q τ
  refine .orE (eq_or_ne (rem τ q) (rem one q)) ?_ ?_
  · ipra_branch inClass with [hq,noDup,hList]
    have h := selected_zero_in_class_one q Q places τ hq inClass noDup hList
    have eq := (congrAdd (congrMul (.eqRefl U) (eqb_of_eq inClass)) (congrMul (.eqRefl U) h)).eqTrans (by ipra_ring)
    exact le_congr eq.eqSymm (.eqRefl _) (le_refl U)
  · ipra_branch outside
    have h := mul_eq_zero_of_right (a := U) (eqb_of_ne outside)
    have eq := (congrAdd h (.eqRefl (U*selected places τ))).eqTrans (zero_add _)
    have bit : (neg (rem τ q ≐ rem one q)::Γ) ⊢[PRAAx] le (selected places τ) one := Common.sg_le_one _
    exact le_congr eq.eqSymm (Common.mul_one_right U) (mul_le_mul_left U bit)

#print axioms masks_le_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDisjointPlaces
