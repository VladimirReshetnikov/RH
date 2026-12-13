import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerRight

/-! The two incident columns in the actual network are singleton
directions evaluated with opposite changes of Frobenius exponent.
This is equality of the full entries before any basis change. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthResidueUnitSearch (coordinateVector)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_cell (p J b F m N Q V T E L u s a e : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hn : Γ ⊢[PRAAx] le one N)
    (hu : Γ ⊢[PRAAx] lt u L) (hs : Γ ⊢[PRAAx] lt s Q)
    (hv : Γ ⊢[PRAAx] entry V u ≐ entry (kroneckerNetwork p J b F m N Q) s)
    (he : Γ ⊢[PRAAx] entry E u ≐ e) :
    Γ ⊢[PRAAx] cell (rightFactor p F V T E m L) a u ≐
      rightEntry p F (coordinateVector F (kroneckerWeight p J b (directionLabel m N s a zero)))
        (entry T u) e := by
  have read := (opposite_cell V m L a u _ ha hu hv).eqTrans
    (kronecker_network_at p J b F m N Q s a zero hs ha hn)
  refine (right_at p F _ T E m L a u ha hu).eqTrans ?_
  ipra_rw [read,he] using [subst_rightEntry]

variable (p J b F m N Q A B E M K r s u a : PTm n)
  (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] lt a m) (hn : Γ ⊢[PRAAx] le one N)
  (hs : Γ ⊢[PRAAx] lt s Q) (hu : Γ ⊢[PRAAx] lt u r)
  (perm : Γ ⊢[PRAAx] routes A B Q r)
  (hF : Γ ⊢[PRAAx] le (pw p J * pw b (Q * directionStride m N)) F)

include hp ha hn hs hu perm hF

theorem kronecker_source_column (he : Γ ⊢[PRAAx] le (entry E u) J) (hb : Γ ⊢[PRAAx] le two b) :
    let U := kroneckerNetwork p J b F m N Q
    let t := entry (entry A u) s
    Γ ⊢[PRAAx] cell ((siteAt U M K A B E r s).columns p F m) a u ≐
      cell (kroneckerRows p (monus J (entry E u)) b F m N t) zero a := by
  intro U t
  have ht := (site_map_at _ _ _ s (route_at A B Q r u perm hu).andE₁ hs).andE₁
  have hi := direction_label_lt m N Q t a zero ht ha hn
  have low := lt_of_lt_of_le (kronecker_weight_lt p J b _ _
    (le_trans Common.one_le_two hp.andE₁) hb hi) hF
  exact (right_cell p J b F m N Q _ (incidentFlags r) _ _ u t a (entry E u)
    ha hn (source_slot r u hu) ht (source_list U A B s r u hu) (source_exponent E r u hu)).eqTrans
      ((kronecker_source_entry p J b F _ _ _ hp he low (source_flag r u hu)).eqTrans
        (kronecker_cell p _ b F m N t a zero ha hn).eqSymm)

theorem kronecker_partner_column (hb : Γ ⊢[PRAAx] lt (pw p (entry E u)) b) :
    let U := kroneckerNetwork p J b F m N Q
    let t := entry (entry A u) s
    Γ ⊢[PRAAx] cell ((siteAt U M K A B E r t).columns p F m) a (r+u) ≐
      cell (kroneckerRows p (J+entry E u) b F m N s) zero a := by
  intro U t
  have back := (site_map_at _ _ _ s (route_at A B Q r u perm hu).andE₁ hs).andE₂
  have hi := direction_label_lt m N Q s a zero hs ha hn
  exact (right_cell p J b F m N Q _ (incidentFlags r) _ _ (r+u) s a (entry E u)
    ha hn (partner_slot r u hu) hs (partner_list_at U A B t r u s hu back)
      (partner_exponent E r u hu)).eqTrans
      ((kronecker_partner_entry p J b F _ _ _ _ hp hi hb hF (partner_flag r u hu)).eqTrans
        (kronecker_cell p _ b F m N s a zero ha hn).eqSymm)

#print axioms kronecker_source_column
#print axioms kronecker_partner_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
