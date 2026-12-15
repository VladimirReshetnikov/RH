import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockRational

/-! A record stores the list of power indices with its length, the
arrays of grades and coordinates for all occurrences, and the extra
grade and rational coefficient. Compute the two corresponding rows
of the ordinary exponential expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalRepresentations (represents_multiply)
open RationalNormalForm (normalize_well_formed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (divisor subst_divisor divisor_positive)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerIndices (v : PTm n) := fstT (fstT v)
def powerLength (v : PTm n) := sndT (fstT v)
def powerGrades (v : PTm n) := fstT (fstT (sndT v))
def powerValues (v : PTm n) := sndT (fstT (sndT v))
def powerExtra (v : PTm n) := fstT (sndT (sndT v))
def powerScalar (v : PTm n) := sndT (sndT (sndT v))

ipra_subst powerIndices
ipra_subst powerLength
ipra_subst powerGrades
ipra_subst powerValues
ipra_subst powerExtra
ipra_subst powerScalar

def powerTerm (p W D v : PTm n) :=
  multiply (powerScalar v) (powerFraction p W D (powerIndices v) (powerGrades v)
    (powerValues v) (powerLength v) (powerExtra v))
ipra_subst powerTerm [subst_multiply]

def selectedGrades (p v : PTm n) :=
  pairT (blockMap blockLast p (powerIndices v) (powerGrades v) (powerLength v)) (powerLength v)
ipra_subst selectedGrades

def selectedWeight (p W D v : PTm n) :=
  powerWeight p W D (powerIndices v) (powerGrades v) (powerValues v)
    (powerLength v) (powerExtra v) (powerScalar v)
ipra_subst selectedWeight

def selectedValues (p W D v : PTm n) :=
  pairT (selectedWeight p W D v) (blockMap blockLast p (powerIndices v) (powerValues v) (powerLength v))
ipra_subst selectedValues

theorem power_term_eq (p W D v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] powerTerm p W D v ≐ expansionTerm p W D (selectedGrades p v) (selectedValues p W D v) := by
  unfold expansionTerm selectedGrades selectedValues
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_multiply,subst_gradedExponentialTerm]
  exact power_fraction_split _ _ _ _ _ _ _ _ _ hp hW hD

#print axioms power_term_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
