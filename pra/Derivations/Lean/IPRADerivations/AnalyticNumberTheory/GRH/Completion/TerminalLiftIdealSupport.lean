import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLocalizedTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFactorQuotient

/-! # The selected quotient with no prescribed support in the relation

The computation still uses the three certified rational primes.
A comparison of two points is specified independently by testing
the generators at every prime ideal over every rational prime.
The localization criterion also expresses integrality using just
denominators outside those prime ideals. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open CyclotomicFrame (frame_table_at)
open RationalDoubleCoset (threeMarks payload frame_point)
open RationalNormRows (globalClass global_class localizedClass localized_class)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)

inductive GlobalCriterion where
  | residues
  | localizations

variable (s : Inputs) (X t : PTm 1)

def globalRelation (L : PTm 2) (J U D x i j : PTm 1)
    (test : GlobalCriterion := .residues) :=
  let T := atLevel s.twist X
  let h := two*fullCount (num 18480) X
  let z := payload U h D x
  let rel := match test with
    | .residues => @globalClass 1
    | .localizations => @localizedClass 1
  rel L T.E T.a (basisTraceGram T.E T.C h) U h D
    (principalFactor s X t).action (extraFactor s X t J).action (pairT i z) (pairT j z)

theorem selected_support {Γ : List (Fm PTm 1)} (L : PTm 2) (w J U D x i j : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    Γ ⊢[PRAAx] Fm.iff (selectedRelation s X t L J U D x i j .primeIdeals)
      (globalRelation s X t L J U D x i j) := by
  have m := selected_matrices s X t w J orig res cert
  unfold selectedMatrices at m
  ipra_rcases m as ⟨hp,hq,hlt,hn,ab,cd,mb,gb⟩
  have reduced := selected_reduction s X t w J orig res srcF cert
  dsimp only at reduced
  exact global_class reduced.andE₁ hp hq hn ab cd mb.andE₁ gb.andE₁

theorem global_quotient_closed (Y L mask : PTm 2) (w J N U D x i j r : PTm 1)
    (test : GlobalCriterion := .residues) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le one U ⟶ le U (two*liftRank X (nearRank X)) ⟶
        quotientFor (.rows threeMarks) Y L mask N s.twist X U D (modulus s X t J)
          (selectedRows s X t J U) x i j r (globalRelation s X t L J U D x i j test)) := by
  refine closeUniv 1 ?_
  have base := (selected_quotient_closed s X t Y L mask w J N U D x i j r .primeIdeals).allOpen
  ipra_enter [orig,res,srcF,srcG,large,cert,hu,rank] with [base]
  have src := (((base.impE orig).impE res).impE srcF).impE srcG
  have q := (((src.impE large).impE cert).impE hu).impE rank
  have e := selected_support s X t L w J U D x i j orig res srcF cert
  refine .andI q.andE₁ (.andI q.andE₂.andE₁ ?_)
  have compare := q.andE₂.andE₂
  have ord := (selected_reduction s X t w J orig res srcF cert).andE₁
  ipra_enter [table,hi,ai,hj,aj] with [compare,e,ord,hu]
  have v := ((((compare.impE table).impE hi).impE ai).impE hj).impE aj
  refine .andI v.andE₁ (.andI v.andE₂.andE₁ ?_)
  have old := v.andE₂.andE₂.iffTrans e
  cases test with
  | residues => exact old
  | localizations =>
    exact old.iffTrans (localized_class ord hu (frame_point (frame_table_at table hi ai))
      (frame_point (frame_table_at table hj aj)))

#print axioms selected_support
#print axioms global_quotient_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
