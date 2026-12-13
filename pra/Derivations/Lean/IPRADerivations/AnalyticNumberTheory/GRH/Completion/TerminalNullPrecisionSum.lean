import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionExponential

/-! Finite weighted expansions at a common prime. At each index L
stores the pair (list of grades, number of factors). Each of X and Y
stores (rational weight, list of raw coordinates). The weights can
include signs and multiplication constants. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)
open RationalPrimeCongruence (value_of_prime_power_congruence)
open RationalDeterminantPrimeCongruence (sameResidueModulo subst_sameResidueModulo terms sum_residue)
open private residue_multiply from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
open TerminalJetExponential (scales subst_scales)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open Valuation (val)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expansionTerm (p W D l x : PTm n) :=
  RationalArithmetic.multiply (fstT x)
    (gradedExponentialTerm p W D (fstT l) (sndT x) (sndT l))
ipra_subst expansionTerm [RationalArithmetic.subst_multiply]

def expansionMatch (p k W D I l x y : PTm n) :=
  sameResidueModulo p (pw p k) (fstT x) (fstT y) ⋏
  gradedList p W D I (fstT l) (sndT x) (sndT l) ⋏
  equalResidues (pw p (succ k)) (sndT l) (sndT x) (sndT y)
ipra_subst expansionMatch [subst_equalResidues]

theorem precision_weighted (p k W D I C l x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] expansionMatch p k W D I l x y) :
    Γ ⊢[PRAAx] sameResidueModulo p (pw p k)
      (expansionTerm p W D l x) (expansionTerm p W D l y) :=
  residue_multiply p _ k _ _ _ _ hp (.eqRefl _) h.andE₁
    (precision_exponential p k W D I C _ _ _ _ hp hW scale hI h.andE₂.andE₁ h.andE₂.andE₂)

def expansionData (p W D L X : PTm n) := pairT (pairT p (pairT W D)) (pairT L X)
ipra_subst expansionData

def expansionBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  expansionTerm (fstT u) (fstT (sndT u)) (sndT (sndT u))
    (entry (fstT v) (var 0)) (entry (sndT v) (var 0))

theorem expansion_body_at (p W D L X i : PTm n) :
    Γ ⊢[PRAAx] inst2 expansionBody i (expansionData p W D L X) ≐
      expansionTerm p W D (entry L i) (entry X i) := by
  ipra_eval [expansionBody,expansionData,subst_expansionTerm,subst_entry]

def expansionSum (p W D L X N : PTm n) :=
  RationalFiniteSum.sum expansionBody N (expansionData p W D L X)
ipra_subst expansionSum [RationalFiniteSum.subst_sum]

def expansionPrecision (p k W D I L X Y N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    expansionMatch (Syn.shift p) (Syn.shift k) (Syn.shift W) (Syn.shift D) (Syn.shift I)
      (entry (Syn.shift L) (var 0)) (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)))
ipra_subst expansionPrecision [Syn.subst_shift,Syn.shift_subst,subst_expansionMatch,subst_entry]

theorem expansion_precision_at (p k W D I L X Y N i : PTm n)
    (h : Γ ⊢[PRAAx] expansionPrecision p k W D I L X Y N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] expansionMatch p k W D I (entry L i) (entry X i) (entry Y i) := by
  ipra_elim h at i with [hi] using [expansionPrecision,subst_expansionMatch,subst_entry]

theorem precision_sum (p k W D I C L X Y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] expansionPrecision p k W D I L X Y N) :
    Γ ⊢[PRAAx] sameResidueModulo p (pw p k)
      (expansionSum p W D L X N) (expansionSum p W D L Y N) := by
  apply sum_residue expansionBody p _ k _ _ _ hp (.eqRefl _)
  unfold terms
  ipra_enter [hi] with [hp,hW,scale,hI,h] using [Fermat.subst_prime,subst_scales,
    subst_expansionPrecision,subst_expansionData,pw,subst_sameResidueModulo]
  ipra_rw [expansion_body_at,expansion_body_at] using [subst_sameResidueModulo]
  exact precision_weighted _ _ _ _ _ _ _ _ _ hp hW scale hI
    (expansion_precision_at _ _ _ _ _ _ _ _ _ _ h hi)

theorem precision_sum_value (p k W D I C L X Y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] expansionPrecision p k W D I L X Y N)
    (hy : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (expansionSum p W D L Y N))
    (hk : Γ ⊢[PRAAx] lt (val p (zabs (numeratorOf (expansionSum p W D L Y N)))) k) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (expansionSum p W D L X N) ⋏
      ZT.eq (RationalPrimeValuation.value p (expansionSum p W D L X N))
        (RationalPrimeValuation.value p (expansionSum p W D L Y N)) := by
  have s := precision_sum _ _ _ _ _ _ _ _ _ _ hp hW scale hI h
  exact value_of_prime_power_congruence p k _ _ hp s.andE₁ s.andE₂.andE₁ hy hk s.andE₂.andE₂

#print axioms precision_weighted
#print axioms expansion_body_at
#print axioms expansion_precision_at
#print axioms precision_sum
#print axioms precision_sum_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
