import IPRADerivations.Algebra.FiniteSeries.BoundedSums
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.WordIndex

/-! # The square of a linear form in packed variables

With radix at least four each variable address lies strictly below
one and a half degree blocks. For smaller radices the stored table
ends at or before the third block. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_letter_half (d L u : PTm n)
    (hd : Γ ⊢[PRAAx] lt two d) (hu : Γ ⊢[PRAAx] lt u L) :
    let B := wordBlock d L
    Γ ⊢[PRAAx] lt (wordIndex d L (pw (succ d) u) one) (B+quo B two) := by
  intro B
  have big : Γ ⊢[PRAAx] le (two * succ (pw (succ d) u)) B := by
    refine le_trans ?_ (pw_le_pw_exp (Common.one_le_succ d) (show Γ ⊢[PRAAx] le (succ u) L from hu))
    ipra_rw [pw_succ]
    have pos := pw_one_le (Common.one_le_succ d (Γ := Γ)) u
    ipra_le! with [hd,pos]
  exact le_congr (by unfold wordIndex B; ipra_ring) (.eqRefl _)
    (add_le_add_left B (Division.le_quo_of_mul_le Common.two_pos big))

variable [Coefficients]

theorem network_form_bound (p F R S d L A Z C : PTm n) (hd : Γ ⊢[PRAAx] lt two d)
    (vars : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift Z) (var 0) ≐ jetMonomial (Syn.shift p) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift L))
        (wordIndex (Syn.shift d) (Syn.shift L) (pw (succ (Syn.shift d)) (var 0)) one)
        (Syn.shift C))) :
    let B := wordBlock d L
    Γ ⊢[PRAAx] jetBound p F (wordLength d L) (linearForm p F R S (wordLength d L) L A Z)
      (B+quo B two) := by
  refine linear_form_bound _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] with [hd] using [subst_wordLength,subst_wordBlock,quo]
  ipra_rw [vars.allOpen.wk.impE hu] using [subst_jetBound]
  exact jet_monomial_bound _ _ _ _ _ _ (word_letter_half _ _ _ hd hu)

theorem network_square_bound (p F R S d L A Z C : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (vars : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      entry (Syn.shift Z) (var 0) ≐ jetMonomial (Syn.shift p) (Syn.shift F)
        (wordLength (Syn.shift d) (Syn.shift L))
        (wordIndex (Syn.shift d) (Syn.shift L) (pw (succ (Syn.shift d)) (var 0)) one)
        (Syn.shift C))) :
    let N := wordLength d L
    let B := wordBlock d L
    Γ ⊢[PRAAx] jetBound p F N (jetPower p F R S N (linearForm p F R S N L A Z) two)
      (B+B+B) := by
  intro N B
  ipra_cases (lt_or_le two d) as [hd,hd] with [hp,vars]
  · refine jet_bound_square _ _ _ _ _ _ B (B+quo B two) hp ?_ ?_
    · exact network_form_bound _ _ _ _ _ _ _ _ _ hd vars
    · exact le_congr (by ipra_ring) (.eqRefl _)
        (add_le_add_left (B+B) (Division.mul_quo_le Common.two_pos))
  · exact jet_bound_length _ _ _ _ _ (le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left B (Order.succ_le_succ hd)))

#print axioms word_letter_half
#print axioms network_form_bound
#print axioms network_square_bound

end LeanProofs.IPRA.Algebra.FiniteSeries
