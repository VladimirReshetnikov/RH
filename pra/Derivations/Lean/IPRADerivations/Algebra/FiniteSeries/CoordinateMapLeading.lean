import IPRADerivations.Algebra.FiniteSeries.ChangeLeading
import IPRADerivations.Algebra.FiniteSeries.EvaluationMap
import IPRADerivations.Algebra.FiniteSeries.InverseTangent
import IPRADerivations.Algebra.FiniteSeries.FilteredCoordinate

/-! # Read the first surviving coefficient after changing coordinates

The original action polynomial may have lower terms. It suffices
that they vanish after applying the coefficient homomorphism.
The image of the inverse iteration has tangent one, irrespective
of whether the coefficient map preserves the chosen scalar codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_generator (φ : PTm 2) (Q D R S p I r s x d E : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D R S p I r s x) :
    let N := succ d
    Γ ⊢[PRAAx] jetMap φ N x (coordinateGenerator Q D R S d E) ≐
      jetAdd p I N (jetMonomial p I N one (coeffUnit p I r s))
        (jetMap φ N x (jetScale Q D N (pred Q) E)) := by
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_add_congr _ _ _ ?_ (.eqRefl _)
  exact (jet_map_monomial _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (jet_monomial_congr _ _ _ (.eqRefl _) hom.andE₂.andE₁)

theorem coordinate_map_leading (φ : PTm 2) (Q D R S p I r s x d E f m : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom φ Q D R S p I r s x)
    (hQ : Γ ⊢[PRAAx] le two Q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw Q D))
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt m (succ d))
    (he : Γ ⊢[PRAAx] jetVanish Q D (succ d) E two)
    (low : Γ ⊢[PRAAx] jetVanish p I (succ d) (jetMap φ (succ d) x f) m)
    (fix : Γ ⊢[PRAAx] coeffMul p I r s (coeffUnit p I r s) (entry (jetMap φ (succ d) x f) m) ≐
      entry (jetMap φ (succ d) x f) m) :
    Γ ⊢[PRAAx] inst2 φ (entry (coordinateAction Q D R S d E f) m) x ≐ inst2 φ (entry f m) x := by
  let N := succ d
  let V := inverseIteration Q D R S d (jetScale Q D N one E) d
  let H := coordinateGenerator Q D R S d E
  let T := jetMap φ N x V
  let A := jetMap φ N x f
  let B := jetMap φ N x (jetScale Q D N (pred Q) E)
  have init := inverse_iteration_initial Q D R S d (jetScale Q D N one E) hQ hD hR hd
    (jet_vanish_scale _ _ _ _ _ _ he)
  have tan : Γ ⊢[PRAAx] entry T one ≐ coeffUnit p I r s :=
    (jet_map_at _ _ _ _ _ (Common.succ_le_succ hd)).eqTrans
      ((congrInst2 φ init.andE₂ (.eqRefl _)).eqTrans hom.andE₂.andE₁)
  have row := change_leading p I r s d A B T m hp hI hr hd low
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom (jet_vanish_scale _ _ _ _ _ _ he))
    (jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom init.andE₁) tan hm hi fix
  have outer := jet_map_eval φ Q D R S p I r s x d N V (evalJet Q D R S d N f H) hom
  have inner := jet_map_eval φ Q D R S p I r s x d N f H hom
  have map := outer.eqTrans (eval_jet_congr _ _ _ _ _ _ (.eqRefl _)
    (inner.eqTrans (eval_jet_congr _ _ _ _ _ _ (.eqRefl _) (jet_map_generator _ _ _ _ _ _ _ _ _ _ _ E hom))))
  refine (jet_map_at _ _ _ _ _ hi).eqSymm.eqTrans ((entry_congr map (.eqRefl _)).eqTrans ?_)
  exact row.eqTrans (jet_map_at _ _ _ _ _ hi)

#print axioms jet_map_generator
#print axioms coordinate_map_leading

end LeanProofs.IPRA.Algebra.FiniteSeries
