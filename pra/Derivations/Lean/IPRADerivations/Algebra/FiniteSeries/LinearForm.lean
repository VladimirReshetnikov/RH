import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.TableSums

/-! # Linear combinations of an internally indexed family of series -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def formData (q F R S N A Z : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT N (pairT A Z))
omit [Coefficients] in
ipra_subst formData

def formBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := sndT (var 1)
  let i := var 0
  jetAct (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (entry (fstT (sndT w)) i) (entry (sndT (sndT w)) i)

theorem form_at (q F R S N A Z i : PTm n) :
    Γ ⊢[PRAAx] inst2 formBody i (formData q F R S N A Z) ≐
      jetAct q F R S N (entry A i) (entry Z i) := by
  ipra_eval [formBody,formData,subst_jetAct,subst_entry]

/-- The row A acts on the first t series in Z. -/
def linearForm (q F R S N t A Z : PTm n) :=
  jetSum formBody q F N t (formData q F R S N A Z)
omit [Coefficients] in
ipra_subst linearForm [subst_jetSum,subst_formData]

/-- A scalar multiplier on a product can be moved into the second factor. -/
theorem jet_mul_scaled (q F R S N a A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] jetScale q F N a (jetMul q F R S N A B) ≐
      jetMul q F R S N A (jetScale q F N a B) := by
  refine (jet_scale_congr _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ hq hF)).eqTrans ?_
  exact (jet_scale_mul _ _ _ _ _ _ _ _ hq).eqSymm.eqTrans (jet_mul_comm _ _ _ _ _ _ _ hq hF)

theorem jet_move_action (q F R S N C A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N C A) B ≐
      jetMul q F R S N A (jetAct q F R S N C B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)).eqTrans ?_
  exact (jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (jet_mul_comm _ _ _ _ _ _ _ pos hF)

#print axioms form_at
#print axioms jet_mul_scaled
#print axioms jet_move_action

end LeanProofs.IPRA.Algebra.FiniteSeries
