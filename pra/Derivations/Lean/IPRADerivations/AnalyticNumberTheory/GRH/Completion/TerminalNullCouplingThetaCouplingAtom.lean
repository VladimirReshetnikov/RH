import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyVector

/-! A single powered coupling with its lambda coefficient and degree cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word subst_word)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Algebra
open RationalArithmetic (select subst_select select_zero select_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def couplingAtom (p d Q b m T e j q F Z : PTm n) :=
  let L := volume Q b m
  select (eqb (monus (couplingDegree p e j) d) zero)
    (jetZero q F (FiniteSeries.wordBlock d L))
    (frequencyTable d L q F (poweredGammaWords p d Q b m T e j) Z)
ipra_subst couplingAtom [subst_select,subst_eqb,subst_couplingDegree,subst_jetZero,subst_volume,
  subst_wordBlock,subst_frequencyTable,subst_poweredGammaWords]

theorem coupling_atom_hit (p d Q b m T e j q F Z : PTm n)
    (h : Γ ⊢[PRAAx] le (couplingDegree p e j) d) :
    Γ ⊢[PRAAx] couplingAtom p d Q b m T e j q F Z ≐
      frequencyTable d (volume Q b m) q F (poweredGammaWords p d Q b m T e j) Z :=
  select_one _ _ _ (eqb_of_eq h)

theorem coupling_atom_miss (p d Q b m T e j q F Z : PTm n)
    (h : Γ ⊢[PRAAx] lt d (couplingDegree p e j)) :
    Γ ⊢[PRAAx] couplingAtom p d Q b m T e j q F Z ≐
      jetZero q F (FiniteSeries.wordBlock d (volume Q b m)) :=
  select_zero _ _ _ (eqb_of_ne (.impI (le_lt_absurd _ .hyp0 h.wk)))

theorem coupling_atom_low (p d Q b m T B e j q F Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q) :
    Γ ⊢[PRAAx] wordLow d (volume Q b m) q F (couplingAtom p d Q b m T e j q F Z) two := by
  ipra_cases (lt_or_le d (couplingDegree p e j)) as [large,room] with [hp,perm]
  · ipra_rw [coupling_atom_miss _ _ _ _ _ _ _ _ _ _ _ large] using [subst_wordLow]
    exact word_low_zero _ _ _ _ _
  · ipra_rw [coupling_atom_hit _ _ _ _ _ _ _ _ _ _ _ room] using [subst_wordLow]
    exact frequency_table_low _ _ _ _ _ _ _ _
      (powered_gamma_homogeneous _ _ _ _ _ _ _ _ _ hp perm room) (coupling_degree_two _ _ _ hp)

#print axioms coupling_atom_hit
#print axioms coupling_atom_miss
#print axioms coupling_atom_low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
