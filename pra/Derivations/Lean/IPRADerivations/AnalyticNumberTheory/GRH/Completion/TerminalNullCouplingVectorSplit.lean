import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRawVector

/-! Project the factorization of an entire list of numerator vectors onto any basis coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_as_residue_sum
  scalarVector scalar_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- Z contains the unreduced numerators. The plan stores the vectors
remaining after splitting off the rounded power of p in each term. -/
def vectorSplits (p D d F : PTm 1) (Z : PTm 2) :=
  let q := pw (Syn.shift p) (Syn.shift d + Syn.shift d)
  let k := rootOrder (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶ Z ≐
    scalarVector q (Syn.shift F) (pw (Syn.shift p) k) s.scalar)

theorem at_fits {Δ : List (Fm PTm 1)} (b d l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (ok : Δ ⊢[PRAAx] s.natural.fits a b d) :
    Δ ⊢[PRAAx] (s.atCoordinate l).natural.fits a b d := by
  ipra_enter [ht] with [hp] using [subst_prime]
  have h := ok.allOpen.wk.impE ht
  exact .andI h.andE₁ (.andI (VectorJet.nat_integral _ _ hp) h.andE₂.andE₂)

theorem at_split {Δ : List (Fm PTm 1)} (D d F l : PTm 1) (Z : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l F)
    (v : Δ ⊢[PRAAx] s.vectorSplits a.p D d F Z) :
    Δ ⊢[PRAAx] (s.atCoordinate l).splits a.p D d (component Z l) := by
  ipra_enter [ht] with [hp,hl] using [subst_prime]
  have e := (entry_congr (v.allOpen.wk.impE ht) (.eqRefl _)).eqTrans
    (scalar_vector_at _ _ _ _ _ hl)
  exact rem_eq_of_eq_rem (Common.pos_pw (Common.pos_of_two_le hp.andE₁) _) e

end SourcePlan

#print axioms SourcePlan.at_fits
#print axioms SourcePlan.at_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
