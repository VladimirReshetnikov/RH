import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisActions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisBodies

/-! Read the action matrix code computed for each site under the common product parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalProductAlgebra (product_multiply)
open MinorSite (subst_diagram subst_count subst_radix subst_valid subst_value subst_programData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minorBody : PTm 2 :=
  let s := var 0
  let t := entry (fstT (var 1)) s
  let D := fstT (sndT (var 1))
  let r := MinorSite.count D s
  MinorSite.value (action t r) (MinorSite.diagram D s) (MinorSite.radix D s) r
    (entry (sndT (sndT (var 1))) s)

theorem minor_at (T D Z s : PTm n) :
    let r := MinorSite.count D s
    Γ ⊢[PRAAx] inst2 minorBody s (data T D Z) ≐ MinorSite.value (action (entry T s) r)
      (MinorSite.diagram D s) (MinorSite.radix D s) r (entry Z s) := by
  ipra_eval [minorBody,data,MinorSite.subst_value,subst_action,subst_count,subst_radix,subst_diagram,
    subst_entry]

theorem factor_product (T D Z Q : PTm n) :
    Γ ⊢[PRAAx] qprod factorBody Q (data T D Z) ≐ factors T D Q := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_data]
  exact (factor_at _ _ _ _).eqTrans (factor_at _ _ _ _).eqSymm

theorem action_value (T D Z Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 minorBody s (data T D Z) ≐
      inst2 MinorSite.valueBody s (MinorSite.programData (actions T D Q) D Z) := by
  refine (minor_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (MinorSite.value_body_at _ _ _ _).eqSymm)
  unfold MinorSite.localValue
  ipra_congr (MinorSite.value (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(actions_at T D Q s hs).eqSymm,.eqRefl (MinorSite.diagram D s),
      .eqRefl (MinorSite.radix D s),.eqRefl (MinorSite.count D s),.eqRefl (entry Z s)]
    using [MinorSite.subst_value]

theorem minor_product (T D Z Q : PTm n) :
    Γ ⊢[PRAAx] qprod minorBody Q (data T D Z) ≐ MinorSite.product (actions T D Q) D Z Q := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_data,subst_actions,subst_programData]
  exact action_value _ _ _ _ _ hs

#print axioms minor_at
#print axioms factor_product
#print axioms action_value
#print axioms minor_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
