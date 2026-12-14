import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingCatalogueSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProduct

/-! Compute the common coordinate multipliers once from the basis products. They do not depend on the chosen vector table. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def basisCell : PTm 2 :=
  entry (inst2 projectBasis (var 0) (fstT (var 1))) (sndT (var 1))

def basisWeights (p F S H K B l : PTm n) :=
  sequence basisCell (pw F K) (pairT (projectData p F S H K B zero) l)
ipra_subst basisWeights [subst_sequence,subst_projectData]

theorem basis_weights_at (p F S H K B l w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw F K)) :
    Γ ⊢[PRAAx] entry (basisWeights p F S H K B l) w ≐
      entry (liftMul p F S H B (wordBasis p F S H K w)) l := by
  refine (sequence_decode basisCell hw).eqTrans ?_
  ipra_eval [basisCell,projectData,wordVectorData,subst_liftMul,subst_entry]

theorem projected_basis_term (p F S H K B T l w : PTm n) (hw : Γ ⊢[PRAAx] lt w (pw F K)) :
    Γ ⊢[PRAAx] inst2 projectedTerm w (pairT (projectData p F S H K B T) l) ≐
      wordWeight F T K w * entry (basisWeights p F S H K B l) w :=
  (projected_term_at p F S H K B T l w).eqTrans (congrMul (.eqRefl _)
    (basis_weights_at _ _ _ _ _ _ _ _ hw).eqSymm)

def projectionCell : PTm 2 :=
  wordWeight (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0) *
    entry (sndT (sndT (var 1))) (var 0)

def projectionSum (F T K Y : PTm n) :=
  ap2 (sumF projectionCell) (pw F K) (pairT (pairT F T) (pairT K Y))
ipra_subst projectionSum

theorem basis_product (p F S H K B T l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (projectionSum F T K (basisWeights p F S H K B l)) (pw p (succ H)) ≐
      entry (liftMul p F S H B (bandProduct p F S H T K)) l := by
  refine Prf.eqTrans ?_ (projected_product _ _ _ _ _ _ _ _ hp hF hl)
  refine congrAp2 remF (sum_congr_bounded projectionCell projectedTerm _ _ _ ?_) (.eqRefl _)
  ipra_enter [hw] using [subst_basisWeights,subst_projectData,subst_pairT]
  ipra_scope w sh Δ shifting [p,F,S,H,K,B,T,l]
  refine Prf.eqTrans ?_ (projected_basis_term p' F' S' H' K' B' T' l' w hw).eqSymm
  ipra_eval [projectionCell,subst_wordWeight,subst_entry]

#print axioms basis_weights_at
#print axioms projected_basis_term
#print axioms basis_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
