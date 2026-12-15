import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! Record the exponent and its total degree together in a quantifier-free support test. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (labelRange totalDegree)
open TerminalFillingKronecker (substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wrong (d U e k : PTm n) :=
  let A := degreeCounts (succ d) e U
  monus one (eqb (pairT (substitutedExponent A (succ d) U) (totalDegree A U)) (pairT e k))
ipra_subst wrong [subst_eqb,substitutedExponent,totalDegree,subst_degreeCounts]

def mismatch : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  wrong (fstT u) (sndT u) (exponent (fstT v) (var 0)) (sndT v)

def homogeneous (d U P k : PTm n) :=
  ap2 (sumF mismatch) (count P) (pairT (pairT d U) (pairT P k)) ≐ zero
ipra_subst homogeneous [subst_count]

theorem mismatch_at (d U P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 mismatch i (pairT (pairT d U) (pairT P k)) ≐
      wrong d U (exponent P i) k := by
  ipra_eval [mismatch,subst_wrong,subst_exponent]

theorem word_at (d U P k i : PTm n) (h : Γ ⊢[PRAAx] homogeneous d U P k)
    (hi : Γ ⊢[PRAAx] lt i (count P)) :
    Γ ⊢[PRAAx] degreeWord d U (exponent P i) k := by
  have z := (mismatch_at d U P k i).eqSymm.eqTrans (sum_zero_elim _ h hi)
  have eq := Common.eq_of_eqb_compl_zero z
  exact .andI (((fst_pair _ _).eqSymm.eqTrans (congrFst eq)).eqTrans (fst_pair _ _))
    (((snd_pair _ _).eqSymm.eqTrans (congrSnd eq)).eqTrans (snd_pair _ _))

theorem homogeneous_of (d U P k : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (count P)) ⟶
      degreeWord (Syn.shift d) (Syn.shift U) (exponent (Syn.shift P) (var 0)) (Syn.shift k))) :
    Γ ⊢[PRAAx] homogeneous d U P k := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi]
  have step := h.allOpen
  simp only [Syn.shift,subst_count] at step
  have e := step.wk.impE hi
  exact (mismatch_at _ _ _ _ _).eqTrans
    (Common.eqb_compl_zero_of_eq (congrPairT e.andE₁ e.andE₂))

#print axioms mismatch_at
#print axioms word_at
#print axioms homogeneous_of

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
