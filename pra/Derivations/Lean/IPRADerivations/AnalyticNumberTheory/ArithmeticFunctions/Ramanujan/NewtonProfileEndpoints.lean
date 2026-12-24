import IPRADerivations.Algebra.FiniteAlgebra.CyclicDilationEndpoints
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonOrbitTotals
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileMajorants

/-! # The two extremal unit dilations

The mixed coefficient changes sign under reflection, while the
majorant takes the same value at both distinguished residues. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open LeanProofs.IPRA.Analysis.RationalArithmetic (negative)
open CyclicRing (times subst_times of_times ofVector of_add of_exact reduce_add reduce_product
  of_dilate_one of_dilate_minus_one dilate_at_one dilate_at_minus_one dilate_at_minus_one_skew_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N u : PTm n}

def oddTerm (N u j : PTm n) := entry (times N (oddWeight N) (dilate N u (profile N j))) zero
ipra_subst oddTerm [subst_entry,subst_times,subst_oddWeight,subst_dilate,subst_profile]

def evenTerm (N u j : PTm n) := entry (times N (evenWeight N) (dilate N u (evenInput N j))) zero
ipra_subst evenTerm [subst_entry,subst_times,subst_evenWeight,subst_dilate,subst_evenInput]

theorem odd_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] oddTerm N one j ≐ oddValue N j :=
  entry_congr (dilate_at_one (oddWeight N) (profile N j) hn) (.eqRefl zero)

theorem odd_minus_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] oddTerm N (monus N one) j ≐ oddValue N j :=
  entry_congr (dilate_at_minus_one (oddWeight N) hn (profile_square j hn).selfAdjoint) (.eqRefl zero)

theorem even_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] evenTerm N one j ≐ evenValue N j :=
  entry_congr (dilate_at_one (evenWeight N) (evenInput N j) hn) (.eqRefl zero)

theorem even_minus_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] evenTerm N (monus N one) j ≐ negative (evenValue N j) := by
  refine dilate_at_minus_one_skew_zero (Y := evenInput N j) (evenWeight N) hn ?_
  rw [evenInput,of_times,map_mul,skew_adjoint hn,(profile_square j hn).selfAdjoint,_root_.neg_mul]

private theorem majorant_peak (j : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (fixed : ∀ k, ofVector Γ N (dilate N u (profile N k)) = ofVector Γ N (profile N k)) :
    Γ ⊢[PRAAx] entry (evenMajorant N u j) zero ≐ evenValue N j := by
  refine entry_congr (of_exact Γ N (reduce_add _ _ _) (reduce_product _ _ _ _) ?_) (.eqRefl zero)
  rw [evenMajorant,of_add,of_times,of_times,of_times,of_evenWeight,of_times,fixed,fixed,
    profile_skew zero hn,profile_skew j hn]
  ring

theorem majorant_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] entry (evenMajorant N one j) zero ≐ evenValue N j :=
  majorant_peak j hn fun k => of_dilate_one (profile N k) hn

theorem majorant_minus_one (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] entry (evenMajorant N (monus N one) j) zero ≐ evenValue N j :=
  majorant_peak j hn fun k =>
    (of_dilate_minus_one (profile N k) hn).trans (profile_square k hn).selfAdjoint

#print axioms odd_one
#print axioms odd_minus_one
#print axioms even_one
#print axioms even_minus_one
#print axioms majorant_one
#print axioms majorant_minus_one

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
