import IPRADerivations.Algebra.FiniteSeries.GapTerm
import IPRADerivations.Algebra.FiniteSeries.WeightedSum
import IPRADerivations.Algebra.FiniteSeries.FrobeniusActionSum

/-! # Apply a gap coefficient to all rows of a pairing -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integer weight may pass through Frobenius. The coefficient C
acts after the power, including when C has nilpotent coordinates. -/
theorem pairing_gap [ModularCoefficients] (g : PTm 2) (p F R S N t M Z W e m j C x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 g (var 0) (Syn.shift x) ≐
        gapTerm (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (linearForm (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
            (Syn.shift t) (entry (Syn.shift M) (var 0)) (Syn.shift Z))
          (Syn.shift e) (Syn.shift j) (Syn.shift C))) :
    Γ ⊢[PRAAx] weightedSum g p F N m W x ≐
      jetAct p F R S N C (jetPower p F R S N (formPairing p F R S N t M Z W e m) (pw p j)) := by
  apply Prf.eqSymm
  refine jet_act_frobenius_sum pairingBody (weightedBody g) _ _ _ _ _ _ _ _ _ j hp hF hR ?_
  ipra_enter [hh] with [hp,hF,hR] using [subst_prime,pw,subst_pairingData,subst_weightedData]
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _)
    (jet_power_congr _ _ _ _ _ (pairing_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _))).eqTrans ?_
  refine (gap_multiplicity _ _ _ _ _ _ _ _ _ _ hp hF hR).eqTrans ?_
  exact (jet_scale_congr _ _ _ (.eqRefl _) (rows.allOpen.wk.impE hh).eqSymm).eqTrans
    (weighted_at _ _ _ _ _ _ _).eqSymm

#print axioms pairing_gap

end LeanProofs.IPRA.Algebra.FiniteSeries
