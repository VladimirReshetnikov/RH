import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupCost

/-!
# The first coordinate axis as an initial point

At the point (Z−I,0,…,0) the translated variables are (Z,I,…,I).
For Z a root at level h below A, the nonzero coordinate has
valuation at least 1/p^A. Thus these points meet the input slope
of a second specialization with any denominator at least p^A.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open CyclotomicAverage (admissible subst_admissible node)
open CyclotomicMultivariate (initial)
open PrimePowerGauss (denom denom_pos)
open RationalBlockTriangular (zeroMat subst_zeroMat integralRect_zeroMat matAdd_comm matAdd_zero_right subst_matAdd)
open RationalCyclicAction (flip commute_zero)
open RationalCyclotomicLattice (action subst_action valid_of_action restrict_action node_integral
  restricted_node_commutes node_localValue)
open RationalLatticeDivisibility (gauge_measured zero_inf)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (increment increment_at)
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H h i s Y A L r : PTm n}

private def axisBody : PTm 2 :=
  condVal (isLt (var 0) one) (fstT (var 1)) (sndT (var 1))

def axis (m Y s : PTm n) := sequence axisBody s (pairT Y (zeroMat m m))
ipra_subst axis [subst_sequence,subst_zeroMat]

theorem axis_at (m Y : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (axis m Y s) i ≐ condVal (isLt i one) Y (zeroMat m m) := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [axisBody,subst_condVal,subst_isLt]

theorem first (m Z : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] matEq (entry (increment m (axis m (matSub Z (identityMat m) m m) s) s s) zero)
      Z m m := by
  ipra_rw [increment_at _ _ (i := zero) hs,axis_at _ _ (i := zero) hs,
    condVal_one (isLt_of_lt (a := zero) (le_refl one))] using [subst_matEq,subst_matAdd]
  exact matEq_trans (matAdd_comm _ _ _ _) (matAdd_sub_cancel _ _ _ _)

theorem other (m Y : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (pos : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] matEq (entry (increment m (axis m Y s) s s) i) (identityMat m) m m := by
  ipra_rw [increment_at _ _ hi,axis_at _ _ hi,condVal_zero (isLt_of_le pos)] using
    [subst_matEq,subst_matAdd]
  exact matAdd_zero_right _ _ _

theorem admissible_zero (r L : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H) :
    Γ ⊢[PRAAx] admissible p U m H r L (zeroMat m m) := by
  have z := integralRect_zeroMat _ m m hp
  have v := valid_of_action hp u
  exact .andI z (.andI (flip (commute_zero _ _))
    (valLE_inf_right _ (zero_inf v (gauge_measured v z) (matEq_refl _ _ _))))

theorem axis_initial (s : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (a : Γ ⊢[PRAAx] admissible p U m H r L Y) :
    Γ ⊢[PRAAx] initial p U m H (axis m Y s) s r L := by
  unfold initial
  ipra_enter [hi] with [hp,u,a] using [subst_prime,subst_action,subst_admissible,subst_axis,subst_entry]
  ipra_scope j sh _
  ipra_rw [axis_at _ _ hi] using [subst_admissible]
  ipra_cases lt_or_le j one as [lt,pos] with [hp,u,a]
  · ipra_rw [condVal_one (isLt_of_lt lt)] using [subst_admissible]
    exact a
  · ipra_rw [condVal_zero (isLt_of_le pos)] using [subst_admissible]
    exact admissible_zero _ _ hp u

theorem radius_floor (hp : Γ ⊢[PRAAx] le two p) (l : Γ ⊢[PRAAx] lt h A)
    (d : Γ ⊢[PRAAx] le (pw p A) L) :
    Γ ⊢[PRAAx] valLE (valFin one L) (valFin one (denom p h)) := by
  have q := le_trans Common.one_le_two hp
  refine valLE_valFin _ _ _ _ (le_trans (pw_one_le q A) d) (denom_pos h hp) ?_
  unfold denom
  have t := Common.pos_of_two_le hp
  have b : Γ ⊢[PRAAx] le (pred p) p := by ipra_le sl (zero_le one) with natEq t
  ipra_le sl d + sl (pw_le_pw_exp q l) + 𝔞 (pw p h)*sl b with natEq (pw_succ p h)

theorem node_initial (s i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hi : Γ ⊢[PRAAx] le h H) (l : Γ ⊢[PRAAx] lt h A)
    (d : Γ ⊢[PRAAx] le (pw p A) L) :
    Γ ⊢[PRAAx] initial p U m H (axis m (node p U m H h i) s) s one L :=
  axis_initial _ hp u (.andI (node_integral _ hp (restrict_action hp u hi))
    (.andI (restricted_node_commutes _ _ _ _ _ _)
      (valLE_trans (radius_floor hp.andE₁ l d) (node_localValue i hp u dim hi).andE₂)))

#print axioms axis_at
#print axioms first
#print axioms other
#print axioms admissible_zero
#print axioms axis_initial
#print axioms radius_floor
#print axioms node_initial

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
