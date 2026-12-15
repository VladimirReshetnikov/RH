import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductDegrees
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralZero

/-! A nonzero product forces every occurrence to have the actual degree of its powered edge. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def wordProduct (p J Z m : PTm n) := entryProduct (blockMap blockProduct p J Z m) m
ipra_subst wordProduct [subst_entryProduct,subst_blockMap]

theorem live_factor (H b d J T m i v : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges) d)
    (live : Γ ⊢[PRAAx] neg (wordProduct a.p J (factorValues a H b d J T m) m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i))) :
    let z := occurrence T i v
    Γ ⊢[PRAAx] degreeWord d (slotCount a.Q b) (atomJ z) (succ (pw a.p (entry a.edges (atomE z)))) := by
  intro z
  have hit := block_entry_nonzero a.p J (factorValues a H b d J T m) m i v live hi hv
  have bound := factor_room a.p J T m a.edges d i v room hi hv
  ipra_by_cases h : degreeWord d (slotCount a.Q b) (atomJ z)
    (succ (pw a.p (entry a.edges (atomE z)))) with *
  · exact h
  exact .botE _ (hit.impE ((factor_value_at a H b d J T m i v hi hv).eqTrans
    (edge_coefficient_off a H b (atomE z) (atomS z) (atomR z) d (atomJ z) (atomL z) bound h)))

theorem priced_factor (H b d C J T m i v : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges) d)
    (live : Γ ⊢[PRAAx] neg (wordProduct a.p J (factorValues a H b d J T m) m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw a.p (entry J i))) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] pricedWord d N C (occurrence (factorLabels a.p J T m) i v)
      (occurrence (factorDegrees a.p J T m a.edges) i v)
      (occurrence (factorGrades a.p J T m d N C) i v) := by
  intro N
  ipra_rw [factor_label_at a.p J T m i v hi hv,factor_degree_at a.p J T m a.edges i v hi hv,
    factor_grade_at a.p J T m d N C i v hi hv] using [subst_pricedWord]
  exact .andI (live_factor a H b d J T m i v room live hi hv) (.eqRefl _)

#print axioms live_factor
#print axioms priced_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
