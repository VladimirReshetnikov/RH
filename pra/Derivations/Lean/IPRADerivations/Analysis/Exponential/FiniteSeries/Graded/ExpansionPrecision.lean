import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.CoordinatePrecision
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Expansion
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.FractionPrecision

/-! The raw numerator can absorb the entire factorial cost. Comparing
the individual coupling coordinates needs just one extra p-adic digit,
independently of the number of factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq eq_add_quo_of_rem_eq)
open RationalPrimeCongruence (congruent)
open RationalDeterminantPrimeCongruence (sameResidueModulo)
open ExponentialScales (scales subst_scales factorialCost)
open ExponentialScalar (divisor divisor_positive divisor_value)
open RationalPrimeDivisibility (precision_natural_fraction)
open RationalIntegerNormalization (normalize)
open GRH.TerminalJetResidueProducts (equalResidues subst_equalResidues)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem precision_raise (p k e c x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le c e)
    (h : Γ ⊢[PRAAx] rem x (pw p k) ≐ rem y (pw p k)) :
    Γ ⊢[PRAAx] rem (pw p e * x) (pw p (k+c)) ≐ rem (pw p e * y) (pw p (k+c)) := by
  have pos := Common.pos_of_two_le hp.andE₁
  have mul : Γ ⊢[PRAAx] pw p e * pw p k ≐ pw p (k+c)*pw p (monus e c) := by
    have en : Γ ⊢[PRAAx] e+k ≐ k+c+monus e c := by ipra_alg with [eq_add_of_le hc]
    ipra_rw [← pw_add,← pw_add,en]
  have eq := eq_add_quo_of_rem_eq (pw_pos' pos k) h
  refine rem_eq_of_eq (pw_pos' pos (k+c)) (k₁ := pw p (monus e c) * quo y (pw p k))
    (k₂ := pw p (monus e c) * quo x (pw p k)) ?_
  ipra_lc 𝔞 (pw p e) * natEq eq - 𝔞 (quo y (pw p k)) * natEq mul + 𝔞 (quo x (pw p k))*natEq mul

theorem precision_exponential_numerator (p k m x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rem x (pw p (k+factorialCost p m)) ≐
      rem y (pw p (k+factorialCost p m))) :
    Γ ⊢[PRAAx] congruent (pw p k) (normalize (ZT.ofNat x) (divisor p m))
      (normalize (ZT.ofNat y) (divisor p m)) := by
  apply precision_natural_fraction _ _ _ _ _ hp (divisor_positive p m hp)
  ipra_rw [divisor_value p m hp]
  exact h

theorem precision_exponential (p k W D I C A X Y m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (hx : Γ ⊢[PRAAx] gradedList p W D I A X m)
    (h : Γ ⊢[PRAAx] equalResidues (pw p (succ k)) m X Y) :
    Γ ⊢[PRAAx] sameResidueModulo p (pw p k) (gradedExponentialTerm p W D A X m)
      (gradedExponentialTerm p W D A Y m) := by
  have hy := precision_graded_list _ _ _ _ _ _ _ _ _ hp hx h
  refine .andI (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW scale hI hx)
    (.andI (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW scale hI hy) ?_)
  unfold gradedExponentialTerm
  apply precision_exponential_numerator _ _ _ _ _ hp
  ipra_rw [graded_numerator _ _ _ _ _ _ _ hx,graded_numerator _ _ _ _ _ _ _ hy]
  exact precision_raise _ _ _ _ _ _ hp (graded_exponential_cover p W D I C A m hp hW scale hI)
    (precision_graded_output _ _ _ _ _ _ _ _ hp h)

#print axioms precision_raise
#print axioms precision_exponential_numerator
#print axioms precision_exponential

/-! ## Comparing weighted sums entry by entry

Each label records a list of grades and a count of factors. Each term
records a rational weight and its list of unreduced coordinates. -/

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)
open RationalPrimeCongruence (value_of_prime_power_congruence)
open RationalDeterminantPrimeCongruence (subst_sameResidueModulo terms sum_residue)
open private residue_multiply from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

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
#print axioms expansion_precision_at
#print axioms precision_sum
#print axioms precision_sum_value

end LeanProofs.IPRA.Analysis.GradedExponential
