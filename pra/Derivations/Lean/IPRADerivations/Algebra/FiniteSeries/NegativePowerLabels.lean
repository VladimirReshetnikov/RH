import IPRADerivations.Algebra.FiniteSeries.NegativePowerRoutes

/-! # Reading negative powers in a table of unit labels

Any representative b with D ∣ p^e + b acts on a label in the
same way as the reduced negative power. This includes e = 0. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ModularArithmetic

theorem negative_action_of_opposite (p D e x b : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (opp : Γ ⊢[PRAAx] dvd D (pw p e+b)) :
    Γ ⊢[PRAAx] rem (negativePower p D e*x) D ≐ rem (x*b) D := by
  have pos := Common.pos_of_one_le hD
  have sum : Γ ⊢[PRAAx] x*b+x*pw p e ≐ (pw p e+b)*x := by ipra_ring
  have same := (negative_action p D e x hD).eqTrans (dvd_mul_all x opp).eqSymm
  exact (Division.rem_idempotent pos).eqSymm.eqTrans
    (rem_of_balanced_add pos (add_comm _ _) sum (.eqRefl _) same)

end ModularArithmetic

namespace ReducedResidues

open ModularArithmetic (negativePower negative_product negative_action negative_action_of_opposite)

theorem forward_label (p D E r a s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (ha : Γ ⊢[PRAAx] lt a r) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (entry (forwardTable p D E r) a) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ label D t ≐ rem (negativePower p D (entry E a)*label D s) D := by
  intro t
  have act := unit_action_label _ _ _ _ hD (negative_product p D (entry E a) hD cop) hs
  have atSite := entry_congr (forward_at p D E r a ha) (.eqRefl s)
  exact .andI (lt_congr atSite.eqSymm (.eqRefl _) act.andE₁)
    ((entry_congr (.eqRefl (labels D)) atSite).eqTrans act.andE₂)

theorem forward_congruence (p D E r a s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (ha : Γ ⊢[PRAAx] lt a r) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (entry (forwardTable p D E r) a) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ dvd D (label D t + label D s*pw p (entry E a)) := by
  intro t
  have h := forward_label p D E r a s hD cop ha hs
  refine .andI h.andE₁ (dvd_congr ?_ (negative_action p D (entry E a) (label D s) hD))
  exact (add_comm _ _).eqTrans (congrAdd h.andE₂.eqSymm (.eqRefl _))

theorem forward_label_of_opposite (p D E r a s b : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (ha : Γ ⊢[PRAAx] lt a r) (hs : Γ ⊢[PRAAx] lt s (phi D))
    (opp : Γ ⊢[PRAAx] dvd D (pw p (entry E a)+b)) :
    let t := entry (entry (forwardTable p D E r) a) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ label D t ≐ rem (label D s*b) D := by
  intro t
  have h := forward_label p D E r a s hD cop ha hs
  exact .andI h.andE₁ (h.andE₂.eqTrans (negative_action_of_opposite _ _ _ _ _ hD opp))

#print axioms forward_label
#print axioms forward_congruence
#print axioms negative_action_of_opposite
#print axioms forward_label_of_opposite

end ReducedResidues
end LeanProofs.IPRA.AnalyticNumberTheory
