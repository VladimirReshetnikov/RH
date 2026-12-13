import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetContraction

/-! A rejected word contributes the zero vector. For every coordinate the mask commutes with reading the scalar code. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalIntegerNormalization (normalize integerCode)
open RationalDeterminantPrimeIntegral (integral)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalJetDivisibility (coefficient subst_coefficient)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at weightedCoordinate weightedVector
  weighted_vector_at subst_weightedCoordinate subst_weightedVector)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalHorner (qzero subst_qzero)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem visible_first (u : PTm n) :
    Γ ⊢[PRAAx] fstT (visibleNat u) ≐ natCode u :=
  (fst_pair _ _).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ (le_refl _)))

theorem visible_zero_first :
    Γ ⊢[PRAAx] fstT (qzero : PTm n) ≐ natCode zero :=
  (congrFst RationalGaussianEmbedding.embed_zero.eqSymm).eqTrans (visible_first _)

def filtered (t u v F : PTm n) := sel (eqb t u) v (sequence zero F zero)
ipra_subst filtered [sel,subst_sequence,subst_eqb]

theorem filtered_at (t u v F l : PTm n) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] fstT (sel (eqb t u) (visibleNat (entry v l)) qzero) ≐
      natCode (entry (filtered t u v F) l) := by
  unfold filtered
  ipra_cases (eq_or_ne t u) as [same,diff] with [hl]
  · refine (congrFst (sel_one (eqb_of_eq same))).eqTrans ((visible_first _).eqTrans ?_)
    exact natCode_congr (entry_congr (sel_one (eqb_of_eq same)) (.eqRefl _)).eqSymm
  · refine (congrFst (sel_zero (eqb_of_ne diff))).eqTrans (visible_zero_first.eqTrans ?_)
    have z : neg (t ≐ u) :: Γ ⊢[PRAAx] entry (sequence zero F zero) l ≐ zero := by
      refine (sequence_decode zero hl).eqTrans ?_
      simp only [inst2,PTm.subst_zero]
      exact .eqRefl _
    exact natCode_congr ((entry_congr (sel_zero (eqb_of_ne diff)) (.eqRefl _)).eqTrans z).eqSymm

#print axioms visible_first
#print axioms visible_zero_first
#print axioms filtered_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorJet
