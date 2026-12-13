import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerDegree

/-! The only in-range exponent with total degree zero is zero. A zeroth power has the reduced unit as its constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open TerminalFillingKronecker (totalDegree)

theorem zero_degree_index (d N j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N))
    (hz : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j N) N ≐ zero) :
    Γ ⊢[PRAAx] j ≐ zero :=
  LiftDual.empty_index d N j (.andI (reencode_degree _ _ _ (Common.one_le_succ d) hj) hz)

theorem coeff_power_zero (p F S H P : PTm n) :
    Γ ⊢[PRAAx] coeff (pw p (succ H)) F (power p F S H P zero) zero ≐
      scalarVector (pw p (succ H)) F one (unit (liftPacket p F S H)) := by
  ipra_rw [power_zero] using [subst_coeff]
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_entry,subst_coeff,subst_initial,subst_scalarVector,subst_unit,subst_liftPacket]
  ipra_scope l sh Δ shifting [p,F,S,H]
  have h := LiftDual.initial_singleton (Γ := Δ) p' F' S' H'
  refine (coeff_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (scalar_vector_at _ _ _ _ _ hl).eqSymm)
  refine congrAp2 remF ?_ (.eqRefl _)
  ipra_rw [h.andE₁,partial_succ,partial_zero,zero_add,eqb_of_eq h.andE₂.andE₁,h.andE₂.andE₂]
    using [subst_partialSum,subst_entry]

#print axioms zero_degree_index
#print axioms coeff_power_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
