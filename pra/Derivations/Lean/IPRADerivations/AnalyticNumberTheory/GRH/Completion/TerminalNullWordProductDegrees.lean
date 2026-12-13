import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleAtom

/-! Compute the label and the full degree of a word of powered edges before evaluating any coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorLabels (p J T m : PTm n) := mapBlocks atomLabel p J T m zero
ipra_subst factorLabels [subst_mapBlocks]

def factorDegrees (p J T m E : PTm n) := mapBlocks atomDegree p J T m (pairT p E)
ipra_subst factorDegrees [subst_mapBlocks]

def wordDegree (p J T m E : PTm n) := mass p J (factorDegrees p J T m E) m
ipra_subst wordDegree [subst_mass,subst_factorDegrees]

def wordIndex (p J T m : PTm n) := mass p J (factorLabels p J T m) m
ipra_subst wordIndex [subst_mass,subst_factorLabels]

theorem factor_label_at (p J T m i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (factorLabels p J T m) i v ≐ atomJ (occurrence T i v) :=
  (map_occurrence atomLabel _ _ _ _ _ _ _ hi hv).eqTrans (atom_label_at _)

theorem factor_degree_at (p J T m E i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (factorDegrees p J T m E) i v ≐
      succ (pw p (entry E (atomE (occurrence T i v)))) :=
  (map_occurrence atomDegree _ _ _ _ _ _ _ hi hv).eqTrans (atom_degree_at _ _ _)

theorem factor_room (p J T m E d i v : PTm n)
    (room : Γ ⊢[PRAAx] le (wordDegree p J T m E) d)
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] lt (pw p (entry E (atomE (occurrence T i v)))) d := by
  have row := le_trans (mass_at p J (factorDegrees p J T m E) m i hi) room
  exact le_congr (factor_degree_at p J T m E i v hi hv) (.eqRefl _)
    (le_trans (coordinate_bound _ _ _ hv) row)

#print axioms factor_label_at
#print axioms factor_degree_at
#print axioms factor_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
