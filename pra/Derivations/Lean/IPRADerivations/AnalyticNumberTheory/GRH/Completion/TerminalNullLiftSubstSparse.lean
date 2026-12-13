import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstMonomial

/-! A finite list of exponent and vector pairs. Repeated exponents are allowed. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def count (P : PTm n) := fstT P
ipra_subst count
def term (P i : PTm n) := entry (sndT P) i
ipra_subst term [subst_entry]
def exponent (P i : PTm n) := fstT (term P i)
ipra_subst exponent [subst_term]
def vector (P i : PTm n) := sndT (term P i)
ipra_subst vector [subst_term]
def make (f : PTm 2) (N x : PTm n) := pairT N (sequence f N x)
ipra_subst make [subst_sequence]

theorem count_make (f : PTm 2) (N x : PTm n) : Γ ⊢[PRAAx] count (make f N x) ≐ N :=
  fst_pair _ _

theorem term_make (f : PTm 2) (N x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] term (make f N x) i ≐ inst2 f i x :=
  (entry_congr (snd_pair _ _) (.eqRefl _)).eqTrans (sequence_decode f hi)

def weights : PTm 2 := pw (sndT (var 1)) (exponent (fstT (var 1)) (var 0))
def vectors : PTm 2 := vector (fstT (var 1)) (var 0)

def eval (q F P z : PTm n) := weightedVector weights vectors q F (count P) (pairT P z)
ipra_subst eval [subst_weightedVector,subst_count]

theorem weight_at (P z i : PTm n) :
    Γ ⊢[PRAAx] inst2 weights i (pairT P z) ≐ pw z (exponent P i) := by
  ipra_eval [weights,subst_exponent]

theorem vector_at (P z i : PTm n) :
    Γ ⊢[PRAAx] inst2 vectors i (pairT P z) ≐ vector P i := by
  ipra_eval [vectors,subst_vector]

theorem coordinate_at (P z i l : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody weights vectors) i (pairT (pairT P z) l) ≐
      pw z (exponent P i) * entry (vector P i) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans
    (congrMul (weight_at _ _ _) (entry_congr (vector_at _ _ _) (.eqRefl _)))

#print axioms count_make
#print axioms term_make
#print axioms weight_at
#print axioms vector_at
#print axioms coordinate_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
