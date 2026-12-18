import IPRADerivations.Analysis.Polynomials.Products.RationalAddressMap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPrimaryPrices

/-! # Addresses read by reflected packet tables

The early packet at column zero supplies all primary maps. Every
remaining map reads the direct packet at r plus a remainder. In both
cases reflection acts on the scalar addresses by the same dictionary. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DivisionBounds (rectangle_bounds)
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (short long)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAddressScale (subst_address address_indices inRange)
open RationalAddressMap (preservesRange subst_preservesRange mapped_in_range)
open RationalArithmetic (select_one select_zero)
open TerminalThetaPolynomial (group response subst_group subst_response)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L W D c k N G X r t : PTm n}

theorem reflected_zero (W D P N G X : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] lt t c) :
    Γ ⊢[PRAAx] cell (reflectedPackets W D P c k N G X r) t zero ≐
      selected (redirect W D) (cell P t zero) N G X :=
  (reflected_at _ _ _ _ _ _ _ ht (le_trans hr hk)).eqTrans (select_one _ _ _ (short _ _ hr))

theorem group_map (P t : PTm n) :
    Γ ⊢[PRAAx] inst2 groupMap t P ≐ group (cell P t zero) := by
  ipra_eval [groupMap]

theorem response_flat (P t G : PTm n) :
    Γ ⊢[PRAAx] inst2 responseMap t (pairT P G) ≐ response (cell P (quo t G) zero) (rem t G) := by
  ipra_eval [responseMap]

theorem auxiliary_flat (P t r k : PTm n) :
    let y := pairT P (pairT r (monus k r))
    let U := cell P (quo t (monus k r)) (r+rem t (monus k r))
    Γ ⊢[PRAAx] inst2 (auxiliaryMap false) t y ≐ fstT U ⋏ inst2 (auxiliaryMap true) t y ≐ sndT U := by
  dsimp only
  refine .andI ?_ ?_ <;> ipra_eval [auxiliaryMap]

theorem reflected_group (W D P N G X : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] lt t c) :
    let A := reflectedPackets W D P c k N G X r
    Γ ⊢[PRAAx] inst2 groupMap t A ≐ matrix (redirect W D) (inst2 groupMap t P) G one := by
  dsimp only
  ipra_rw [group_map,group_map] using [subst_matrix]
  ipra_rw [reflected_zero W D P N G X hr hk ht] using [subst_group]
  exact (snd_pair _ _).sndE

theorem reflected_response (W D P N X : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] lt t (c*G)) :
    let A := reflectedPackets W D P c k N G X r
    Γ ⊢[PRAAx] inst2 responseMap t (pairT A G) ≐
      matrix (redirect W D) (inst2 responseMap t (pairT P G)) X N := by
  dsimp only
  have h := rectangle_bounds _ _ _ ht
  ipra_rw [response_flat,response_flat] using [subst_matrix]
  ipra_rw [reflected_zero W D P N G X hr hk h.andE₁] using [subst_response]
  exact response_at _ _ _ _ _ _ h.andE₂

theorem reflected_auxiliary (W D P N G X : PTm n)
    (hk : Γ ⊢[PRAAx] le r k) (ht : Γ ⊢[PRAAx] lt t (c*monus k r)) :
    let y := fun A => pairT A (pairT r (monus k r))
    let A := reflectedPackets W D P c k N G X r
    Γ ⊢[PRAAx] inst2 (auxiliaryMap false) t (y A) ≐
      matrix (redirect W D) (inst2 (auxiliaryMap false) t (y P)) G N ⋏
      inst2 (auxiliaryMap true) t (y A) ≐
      matrix (redirect W D) (inst2 (auxiliaryMap true) t (y P)) G one := by
  dsimp only
  have h := rectangle_bounds _ _ _ ht
  let a := rem t (monus k r)
  have hj : Γ ⊢[PRAAx] lt (r+a) k := by
    ipra_le! with [eq_add_of_le hk,h.andE₂]
  have e := (reflected_at W D P N G X r h.andE₁ hj).eqTrans
    (select_zero _ _ _ (long _ _ (le_add_right r a)))
  have a₁ := auxiliary_flat (Γ := Γ) (reflectedPackets W D P c k N G X r) t r k
  have a₂ := auxiliary_flat (Γ := Γ) P t r k
  refine .andI ?_ ?_
  · ipra_rw [a₁.andE₁,a₂.andE₁,e] using [subst_matrix]
    exact fst_pair _ _
  ipra_rw [a₁.andE₂,a₂.andE₂,e] using [subst_matrix]
  exact snd_pair _ _

theorem reflected_primary {P : PTm n}
    (ok : Γ ⊢[PRAAx] preservesRange L (redirect W D))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] primaryRange L P c N G X) :
    Γ ⊢[PRAAx] primaryRange L (reflectedPackets W D P c k N G X r) c N G X := by
  unfold primaryRange inRange
  refine .andI ?_ ?_ <;>
    ipra_enter [hu] with [ok,hr,hk,h] using [subst_preservesRange,subst_redirect,subst_primaryRange,
      subst_reflectedPackets,subst_address,subst_length]
  · exact mapped_in_range ok h.andE₁ hu (reflected_response _ _ _ _ _ hr hk (address_indices hu).andE₁)
  exact mapped_in_range ok h.andE₂ hu (reflected_group _ _ _ _ _ _ hr hk (address_indices hu).andE₁)

theorem reflected_auxiliary_range {P : PTm n} (X : PTm n)
    (ok : Γ ⊢[PRAAx] preservesRange L (redirect W D)) (hk : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] auxiliaryRange L P c N k G r) :
    Γ ⊢[PRAAx] auxiliaryRange L (reflectedPackets W D P c k N G X r) c N k G r := by
  dsimp only [auxiliaryRange,inRange]
  refine .andI ?_ ?_ <;>
    ipra_enter [hu] with [ok,hk,h] using [subst_preservesRange,subst_redirect,subst_auxiliaryRange,
      subst_reflectedPackets,subst_address,subst_length]
  · exact mapped_in_range ok h.andE₁ hu
      (reflected_auxiliary _ _ _ _ _ _ hk (address_indices hu).andE₁).andE₁
  exact mapped_in_range ok h.andE₂ hu
    (reflected_auxiliary _ _ _ _ _ _ hk (address_indices hu).andE₁).andE₂

#print axioms reflected_primary
#print axioms reflected_auxiliary_range

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
