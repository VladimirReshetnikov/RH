import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleAddress

/-! Apply the pivot history to the addresses before sampling.
Checking the two unselected packet families now suffices for
the full table of sample readings. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)
open SpreadColumnBasis (lifted subst_lifted primary_column secondary_column lifted_primary lifted_secondary)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow agreement_at subst_coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (W P Z d i c k G X A B v m s r Y H : PTm n)

theorem lift_entry (t j : PTm n)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (f : Γ ⊢[PRAAx] coefficientAgreement (addressTable W P d i c k m G X m) Y (k*c) m)
    (g : Γ ⊢[PRAAx] coefficientAgreement (addressTable W Z d i c k s G X zero) H (k*c) s)
    (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v) :
    let L := lifted A B P Z c v m s
    Γ ⊢[PRAAx] recode (cell (addressTable W L d i c k v G X r) t j) ≐
      recode (cell (lifted A B Y H (k*c) v m s) t j) := by
  intro L
  ipra_cases (lt_or_le j r) as [early,late] with [ht,hj,h,e,f,g]
  · have first := lt_congr (.eqRefl _) e early
    have pos := primary_column A B v m s j h first
    have addr := lifted_primary A B P Z c v m s _ j h (class_lt ht) first
    have a := primary_address W L d i c k v G X r t j _ ht hj early addr
    have b := primary_address W P d i c k m G X m t _ _ ht pos pos (.eqRefl _)
    exact (recode_congr (a.eqTrans b.eqSymm)).eqTrans
      ((agreement_at _ _ _ _ _ _ f ht pos).eqTrans
        (recode_congr (lifted_primary _ _ _ _ _ _ _ _ _ _ h ht first)).eqSymm)
  · have last := le_congr e (.eqRefl _) late
    have pos := (secondary_column A B v m s j h last hj).andE₂
    have addr := lifted_secondary A B P Z c v m s _ j h (class_lt ht) last hj
    have a := extra_address W L d i c k v G X r t j _ ht hj late addr
    have b := extra_address W Z d i c k s G X zero t _ _ ht pos (zero_le _) (.eqRefl _)
    exact (recode_congr (a.eqTrans b.eqSymm)).eqTrans
      ((agreement_at _ _ _ _ _ _ g ht pos).eqTrans
        (recode_congr (lifted_secondary _ _ _ _ _ _ _ _ _ _ h ht last hj)).eqSymm)

theorem address_lift
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (f : Γ ⊢[PRAAx] coefficientAgreement (addressTable W P d i c k m G X m) Y (k*c) m)
    (g : Γ ⊢[PRAAx] coefficientAgreement (addressTable W Z d i c k s G X zero) H (k*c) s) :
    let L := lifted A B P Z c v m s
    Γ ⊢[PRAAx] coefficientAgreement (addressTable W L d i c k v G X r)
      (lifted A B Y H (k*c) v m s) (k*c) v := by
  dsimp only
  unfold coefficientAgreement equalRow
  ipra_enter [ht,hj] with [h,e,f,g] using [subst_rank,subst_transpose,subst_coefficientAgreement,
    subst_addressTable,subst_lifted,subst_recode,subst_cell]
  exact lift_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h e f g ht hj

#print axioms lift_entry
#print axioms address_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
