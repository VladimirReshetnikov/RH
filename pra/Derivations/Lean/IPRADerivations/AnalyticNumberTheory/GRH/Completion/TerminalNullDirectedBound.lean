import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDirectedCredits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceGainColumns
import IPRADerivations.Algebra.FiniteSeries.GapPowerSums

/-! # Sum the local prime estimate over the actual directed matrix

Read the original gain by columns. The power attached to each
column is independent of the site and the total height at a site
is independent of the column. Keep the signed adjustments as two
natural sums, with the same denominator as the prime gain. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Algebra.FiniteSeries (gapPowerBody gapPowerSum gap_power_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SeparableMatrixBound
  (matrix_sum columnBound subst_columnBound)
open LeanProofs.IPRA.Foundations.SequenceRectangle (grid)
open ReducedResidues (forwardTable inverseTable subst_forwardTable subst_inverseTable)
open TerminalNullChoice (gainCell gainInputs subst_gainInputs gainData subst_gainData
  gain_column_at columnGain)
open TerminalNullChoice.Stage (table level baseShift columnOffset boxOffset subst_table
  subst_level subst_baseShift subst_columnOffset subst_boxOffset)
open TerminalLocalPrimeGain (multiplicity)
open TerminalOriginalPrimeGainSum (subst_multiplicity)
open Totient (phi)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def uniformRates (d p E r den I : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift r) ⟶
    Syn.shift den*multiplicity (Syn.shift d) (Syn.shift p) (entry (Syn.shift E) (var 0)) ≐
      two*Syn.shift I)

ipra_subst uniformRates [Syn.shift_subst,Syn.subst_shift,subst_multiplicity,subst_entry]

theorem positive_fee_bound (d p J q D places x N b m h j g M E r den I : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (D*N) b)
    (cop : Γ ⊢[PRAAx] gcd p D ≐ one) (hm : Γ ⊢[PRAAx] lt one m)
    (hh : Γ ⊢[PRAAx] le one h) (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (limited : Γ ⊢[PRAAx] boundedEdges E J r) (rates : Γ ⊢[PRAAx] uniformRates d p E r den I) :
    let Q := phi D
    let A := residueOrders D q x b
    let W := residueWeights D places x N b
    let K := table A W m h j g Q
    let R := forwardTable p D E r
    let S := inverseTable p D E r
    let B := columnOffset m h j g
    let H := boxOffset m h j g
    let z := gainInputs d p q D places x N b m
    let y := creditParams d p N M A W m B H R E
    Γ ⊢[PRAAx] le
      (den*pw p J*(columnGain D E r z + totalCredit false Q r y) +
        two*I*fact N*directedFees p J M K R S E (level m h j) r Q)
      (two*I*fact N*gapPowerSum p J E r*stageHeight A W m B H Q +
        den*pw p J*totalCredit true Q r y) := by
  intro Q A W K R S B H z y
  unfold directedFees
  ipra_rw [fubini directedMatrix Q r (siteData p J M K R S E (level m h j) r)]
  refine matrix_sum (grid gainCell) (creditMatrix false) directedMatrix (creditMatrix true)
    gapPowerBody stageHeightBody Q r (den*pw p J) (two*I*fact N)
    (gainData D E z) y (siteData p J M K R S E (level m h j) r) y (pairT (pairT p J) E)
    (heightParams A W m B H) ?_
  ipra_enter [ha] with [hp,hD,hx,hN,hb,div,cop,hm,hh,room]
    using [Q,A,W,K,R,S,B,H,z,y,subst_columnBound,subst_baseShift,subst_residueOrders,subst_residueWeights,
      subst_forwardTable,subst_inverseTable,subst_table,subst_columnOffset,subst_boxOffset,
      subst_level,subst_siteData,subst_gainData,subst_gainInputs,subst_creditParams,subst_heightParams,
      phi,fact,pw,dvd,rem,subst_ap2,↓Gcd.subst_gcd]
  have he := limited.allOpen.wk.impE ha
  have rate := rates.allOpen.wk.impE ha
  unfold columnBound
  ipra_enter [hs] with [hp,hD,hx,hN,hb,div,cop,hm,hh,room,ha,he,rate]
    using [subst_baseShift,subst_residueOrders,subst_residueWeights,subst_forwardTable,subst_inverseTable,
      subst_table,subst_columnOffset,subst_boxOffset,subst_level,subst_siteData,subst_gainData,
      subst_gainInputs,subst_creditParams,subst_heightParams,subst_multiplicity,subst_entry,
      phi,fact,pw,dvd,rem,subst_ap2,↓Gcd.subst_gcd,subst_inst2]
  ipra_rw [gain_column_at,credit_matrix_at,directed_matrix_at,gap_power_at,stage_height_at,credit_matrix_at]
  exact directed_inequality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hD hx hN hb div cop hm hh room
    hs ha he rate

#print axioms positive_fee_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
