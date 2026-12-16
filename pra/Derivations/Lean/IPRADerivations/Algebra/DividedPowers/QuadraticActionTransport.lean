import IPRADerivations.Algebra.DividedPowers.TranslatedMap
import IPRADerivations.Algebra.DividedPowers.ScalarActionLeading
import IPRADerivations.Algebra.FiniteSeries.JetMapRescale
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.HenselNewtonLift
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # The action of a square root of `−δ` comes from the quadratic packet

An action of a multiplier on the translated coordinate of the curve passes
through every coefficient homomorphism (`speed_action_map`): clearing, the
recurrence, the rescaling and the evaluation of a series all commute with it.

Let `(q, J, r, s)` be a monic packet with an element `α`, fixed by the unit,
with `α² = −δ`. The quadratic packet `(q, 2, w² = −δ)` maps into it by
evaluation at `α`, and the generator `w` goes to `α`
(`quadratic_inclusion`). So an action of `w` on the translated coordinate
over the quadratic packet, at a parameter `a₀`, gives the action of `α` over
`(q, J, r, s)` at the image of `a₀` (`quadratic_action_transport`), and at
any parameter equal to that image, for example the image of a parameter of
a third packet under another homomorphism (`quadratic_action_at`). A scalar
parameter of any packet is such an image (`scalar_parameter_image`).

The quadratic packet contains no uniformizer and no scalar of the inert
criterion: the action of the speed required by that criterion, in the
translated extension of the weighted packet, is the image of the action of
`w = √−δ` over `(ℤ/q)[w]/(w² + δ)`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- An action on the translated coordinate passes through a coefficient homomorphism. -/
theorem speed_action_map (φ : PTm 2) (p k F R S J r s x d a α g : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hom : Γ ⊢[PRAAx] coeffHom φ (pw p k) F R S (pw p k) J r s x)
    (sym : Γ ⊢[PRAAx] jetRescale (pw p k) F R S (succ d) α (translatedCoordinate p k F R S d a) ≐
      evalJet (pw p k) F R S d (succ d) (translatedCoordinate p k F R S d a) g) :
    Γ ⊢[PRAAx] jetRescale (pw p k) J r s (succ d) (inst2 φ α x)
        (translatedCoordinate p k J r s d (inst2 φ a x)) ≐
      evalJet (pw p k) J r s d (succ d) (translatedCoordinate p k J r s d (inst2 φ a x))
        (jetMap φ (succ d) x g) := by
  have e1 := jet_map_congr φ (succ d) x sym
  have l := jet_map_rescale φ (pw p k) F R S (pw p k) J r s x (succ d) α
    (translatedCoordinate p k F R S d a) hom
  have rr := jet_map_eval φ (pw p k) F R S (pw p k) J r s x d (succ d)
    (translatedCoordinate p k F R S d a) g hom
  have ty := jet_map_translated_y φ p k F R S J r s x d a hq hF hR hJ hr hom
  have both := l.eqSymm.eqTrans (e1.eqTrans rr)
  ipra_rw [ty] at both using [subst_jetRescale,subst_evalJet]
  exact both

variable [MonicCoefficients] [CoordinateCoefficients]

/-- The quadratic packet `w² = −δ` maps into any packet with a normalized square root `α` of
`−δ`, and its generator goes to `α`. -/
theorem quadratic_inclusion (q S₀ J r s α δ : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hα : Γ ⊢[PRAAx] coeffMul q J r s (coeffUnit q J r s) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul q J r s α α ≐ coeffScale q J (pred q) (coeffScalar q J r s δ)) :
    let ξ := packedEvalData q J r s α two
    Γ ⊢[PRAAx] coeffHom packedEvalBody q two (weightedRoot q (pred q) δ) S₀ q J r s ξ ⋏
      inst2 packedEvalBody (basis q two one) ξ ≐ α := by
  intro ξ
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => MonicCoefficients.monic_unit_action q F R S A hq hF hR⟩
  have red : Γ ⊢[PRAAx] coeffScale q J one α ≐ α :=
    (monic_unit_action q J r s α hq hJ hr).eqSymm.eqTrans hα
  have root : Γ ⊢[PRAAx] coeffPower q J r s α two ≐
      coeffScale q J (pred q) (coeffScale q J δ (coeffUnit q J r s)) :=
    (coeff_power_two_eq_mul q J r s α hq hJ hr red).eqTrans sqα
  refine .andI (monic_eval_weighted_hom q (pred q) two S₀ δ J r s α hq (le_refl two) hJ hr root) ?_
  refine (monic_eval_at q J r s α two (basis q two one)).eqTrans ?_
  exact (monic_eval_basis q J r s α two one hq hJ hr (Common.lt_succ_of_le (le_refl one))).eqTrans
    (coeff_power_one_of_red q J r s α hq hJ hr red)

/-- The action of `w = √−δ` over the quadratic packet gives the action of `α` over any packet
with a normalized square root `α` of `−δ`, at the image of the parameter. -/
theorem quadratic_action_transport (p k S₀ J r s d a₀ α δ g₀ : PTm n)
    (hk : Γ ⊢[PRAAx] le two (pw p k))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (sym : let q := pw p k
      let R₂ := weightedRoot q (pred q) δ
      Γ ⊢[PRAAx] jetRescale q two R₂ S₀ (succ d) (basis q two one)
          (translatedCoordinate p k two R₂ S₀ d a₀) ≐
        evalJet q two R₂ S₀ d (succ d) (translatedCoordinate p k two R₂ S₀ d a₀) g₀) :
    let q := pw p k
    let ξ := packedEvalData q J r s α two
    Γ ⊢[PRAAx] jetRescale q J r s (succ d) α
        (translatedCoordinate p k J r s d (inst2 packedEvalBody a₀ ξ)) ≐
      evalJet q J r s d (succ d) (translatedCoordinate p k J r s d (inst2 packedEvalBody a₀ ξ))
        (jetMap packedEvalBody (succ d) ξ g₀) := by
  intro q ξ
  have pos := le_trans Common.one_le_two hk
  have inc := quadratic_inclusion q S₀ J r s α δ hk hJ hr hα sqα
  have h2 : Γ ⊢[PRAAx] lt (weightedRoot q (pred q) δ) (pw q two) :=
    weighted_root_lt q (pred q) two δ pos Common.one_le_two
  have moved := speed_action_map packedEvalBody p k two (weightedRoot q (pred q) δ) S₀ J r s
    (packedEvalData q J r s α two) d a₀ (basis q two one) g₀ hk Common.one_le_two h2 hJ hr inc.andE₁ sym
  have gen := inc.andE₂
  ipra_rw [gen] at moved using [subst_jetRescale]
  exact moved

/-- The same at any parameter equal to the image of `a₀`. -/
theorem quadratic_action_at (p k S₀ J r s d a₀ α δ g₀ P : PTm n)
    (hk : Γ ⊢[PRAAx] le two (pw p k))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw (pw p k) J))
    (hα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s (coeffUnit (pw p k) J r s) α ≐ α)
    (sqα : Γ ⊢[PRAAx] coeffMul (pw p k) J r s α α ≐
      coeffScale (pw p k) J (pred (pw p k)) (coeffScalar (pw p k) J r s δ))
    (sym : let q := pw p k
      let R₂ := weightedRoot q (pred q) δ
      Γ ⊢[PRAAx] jetRescale q two R₂ S₀ (succ d) (basis q two one)
          (translatedCoordinate p k two R₂ S₀ d a₀) ≐
        evalJet q two R₂ S₀ d (succ d) (translatedCoordinate p k two R₂ S₀ d a₀) g₀)
    (hpar : Γ ⊢[PRAAx] inst2 packedEvalBody a₀ (packedEvalData (pw p k) J r s α two) ≐ P) :
    let q := pw p k
    let ξ := packedEvalData q J r s α two
    Γ ⊢[PRAAx] jetRescale q J r s (succ d) α (translatedCoordinate p k J r s d P) ≐
      evalJet q J r s d (succ d) (translatedCoordinate p k J r s d P)
        (jetMap packedEvalBody (succ d) ξ g₀) := by
  intro q ξ
  have moved := quadratic_action_transport p k S₀ J r s d a₀ α δ g₀ hk hJ hr hα sqα sym
  ipra_rw [hpar] at moved using [subst_jetRescale,subst_evalJet,subst_translatedCoordinate]
  exact moved

omit [MonicCoefficients] in
/-- A scalar has the same image under any two coefficient homomorphisms into one packet. -/
theorem scalar_parameter_image (f g : PTm 2) (q F R S F' R' S' J r s x y c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (homf : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (homg : Γ ⊢[PRAAx] coeffHom g q F' R' S' q J r s y) :
    Γ ⊢[PRAAx] inst2 f (coeffScalar q F R S c) x ≐ inst2 g (coeffScalar q F' R' S' c) y :=
  (map_scalar_value f q F R S q J r s x c hq hq homf).eqTrans
    (map_scalar_value g q F' R' S' q J r s y c hq hq homg).eqSymm

#print axioms speed_action_map
#print axioms quadratic_inclusion
#print axioms quadratic_action_transport
#print axioms quadratic_action_at
#print axioms scalar_parameter_image

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
