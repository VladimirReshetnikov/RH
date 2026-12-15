import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalAdjustment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftBandProof
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftColumn

/-! Recover the actual retained coordinate from a fixed grid of
minor evaluations. The transform works for every padded word. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis

export RationalPrimeDivisibility (adjust subst_adjust adjust_mul)

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalFubini (columnFirst)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def horizon := bound a.records a.fullBase a.degree a.Q

def transform (H b l : PTm 1) :=
  fixedData a.p a.degree a.S H a.Q (a.commonFactor H b) l a.J a.spacing (horizon a)

theorem retained_expansion (H b l v : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree) :
    let m := succ (horizon a)
    Δ ⊢[PRAAx] qAgrees a.p (succ H)
      (visibleNat (entry (liftMul a.p a.degree a.S H (a.commonFactor H b) (a.retainedProduct H v)) l))
      (columnFirst square (pw a.degree a.Q) (pw m a.Q)
        (fullData (transform a H b l) a.records a.fullBase v m a.Q)) := by
  intro m
  have hF := a.positive hp
  have hB : Δ ⊢[PRAAx] le one a.fullBase := Common.one_le_succ _
  have e := projected_product a.p a.degree a.S H a.Q (a.commonFactor H b) (vectors a H v) l hp hF hl
  have t := band_identity (Δ := Δ) a H v
  have main := e.eqTrans (entry_congr
    (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl _) t) (.eqRefl l))
  exact q_agree_trans hp (visible_remainder _ _ _ _ hp main.eqSymm)
    (agrees_sum a.p a.degree a.S H a.Q (a.commonFactor H b) l a.J a.spacing
      a.records a.fullBase v hp hF hB)

theorem target_expansion (P b l v : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree) :
    let m := succ (horizon a)
    Δ ⊢[PRAAx] qAgrees a.p (succ P) (ImageReadout.targetWeight a P b l v)
      (columnFirst square (pw a.degree a.Q) (pw m a.Q)
        (fullData (transform a (succ P) b l) a.records a.fullBase v m a.Q)) :=
  q_agree_mono hp (le_succ_self _) (retained_expansion a (succ P) b l v hp hl)

#print axioms retained_expansion
#print axioms target_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
