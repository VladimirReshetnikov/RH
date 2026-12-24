import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMassGaps
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProfileWeights
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ProjectedUnitOrbit

/-! # Strict bounds for the two unit sums

The odd majorant is a single pairing. In even degree the two
summands shift opposite factors by one. Both sums are strictly
below four times the value of the corresponding test at one. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr subst_entry)
open CyclicRing (times subst_times)
open CyclicUnitOrbit (payload subst_payload body)
open RationalAlgebra (add_congr multiply_congr multiply_associative multiply_commutative multiply_add)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add multiply)
open RationalFiniteSum (sum)
open RationalSignedInteger (natCode)
open RationalSumAdditivity (addedBody sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def oddData (N j : PTm n) := payload N (oddWeight N) (profile N j) zero
ipra_subst oddData [subst_payload,subst_oddWeight,subst_profile]

def evenData (N j : PTm n) :=
  pairT (payload N (profile N one) (profile N j) zero)
    (payload N (profile N zero) (profile N (succ j)) zero)
ipra_subst evenData [subst_pairT,subst_payload,subst_profile]

def oddValue (N j : PTm n) := entry (times N (oddWeight N) (profile N j)) zero
ipra_subst oddValue [subst_entry,subst_times,subst_oddWeight,subst_profile]

def evenValue (N j : PTm n) :=
  entry (times N (evenWeight N) (times N (skew N) (profile N j))) zero
ipra_subst evenValue [subst_entry,subst_times,subst_evenWeight,subst_skew,subst_profile]

theorem odd_value_four (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] multiply (natCode (num 4)) (oddValue N j) ≐
      add (add (mass N j) (multiply (natCode two) (mass N (succ j)))) (mass N (succ (succ j))) := by
  have h1 := le_trans Common.one_le_two hn
  exact ipra_chain [← rational_scale_at N (natCode (num 4)) (times N (oddWeight N) (profile N j)) zero h1,
    entry_congr (oddWeight_four j hn) (.eqRefl zero), rational_add_at _ _ _ _ h1,
    add_congr ((rational_add_at _ _ _ _ h1).eqTrans
      (add_congr (.eqRefl _) (rational_scale_at _ _ _ _ h1))) (.eqRefl _)]

theorem even_value_four (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] multiply (natCode (num 4)) (evenValue N j) ≐
      multiply (natCode two) (add (mass N (succ j)) (mass N (succ (succ j)))) := by
  have h1 := le_trans Common.one_le_two hn
  exact ipra_chain [← rational_scale_at N (natCode (num 4))
      (times N (evenWeight N) (times N (skew N) (profile N j))) zero h1,
    entry_congr (evenWeight_four j hn) (.eqRefl zero), rational_scale_at _ _ _ _ h1,
    multiply_congr (.eqRefl _) (rational_add_at _ _ _ _ h1)]

private theorem profile_total (A j : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (fixed : CyclicRing.ofVector Γ N (Ramanujan.rationalProjector N) * CyclicRing.ofVector Γ N A =
      CyclicRing.ofVector Γ N A) :
    Γ ⊢[PRAAx] sum body N (payload N A (profile N j) zero) ≐
      multiply (natCode N) (multiply (entry A zero) (mass N j)) :=
  ipra_chain [Ramanujan.sum_pairing (i := zero) (le_trans Common.one_le_two hn) hn
      fixed (profile_fixed j hn), multiply_associative _ _ _,
    multiply_congr (.eqRefl _) (multiply_commutative _ _)]

theorem odd_total (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] sum body N (oddData N j) ≐
      multiply (natCode N) (multiply (add (mass N zero) (mass N one)) (mass N j)) :=
  (profile_total _ j hn (oddWeight_fixed hn)).eqTrans
    (multiply_congr (.eqRefl _) (multiply_congr
      (rational_add_at _ _ _ _ (le_trans Common.one_le_two hn)) (.eqRefl _)))

theorem even_total (j : PTm n) (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] sum (addedBody body body) N (evenData N j) ≐ multiply (natCode N)
      (add (multiply (mass N one) (mass N j)) (multiply (mass N zero) (mass N (succ j)))) :=
  ipra_chain [sum_additive body body N (payload N (profile N one) (profile N j) zero)
      (payload N (profile N zero) (profile N (succ j)) zero),
    add_congr (profile_total _ j hn (profile_fixed one hn))
      (profile_total _ (succ j) hn (profile_fixed zero hn)), ← multiply_add _ _ _]

theorem orbit_gaps (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N) :
    Γ ⊢[PRAAx] neg (rationalLE (multiply (natCode (num 4)) (oddValue N j))
      (sum body N (oddData N j))) ⋏
      neg (rationalLE (multiply (natCode (num 4)) (evenValue N j))
        (sum (addedBody body body) N (evenData N j))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have gaps := mass_gaps j large
  exact .andI
    (.impI (gaps.andE₁.wk.impE (rationalLE_congr (odd_value_four j hn).wk (odd_total j hn).wk .hyp0)))
    (.impI (gaps.andE₂.wk.impE (rationalLE_congr (even_value_four j hn).wk (even_total j hn).wk .hyp0)))

#print axioms odd_value_four
#print axioms even_value_four
#print axioms odd_total
#print axioms even_total
#print axioms orbit_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
