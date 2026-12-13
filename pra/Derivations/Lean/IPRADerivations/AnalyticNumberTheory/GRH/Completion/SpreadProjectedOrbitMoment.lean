import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitSubgroup
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitTwelfth

/-! Obtain the ambient identity defect from the twelfth-power second moment and termwise Bessel equivariance. Only the subgroup rows have to satisfy the equivariance tests. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadLinkYoung (deviation_test)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Ω : Set (Fm PTm n)}

def arithmetic (S : PTm 3) (index V : PTm 2) (M J L d y b z : PTm n) :=
  moment (amplitudes S index) (principal V) J L d b (packet M d y) (pairT d z)
ipra_subst arithmetic

theorem identity_of_moment (S : PTm 3) (index V : PTm 2) (M J L d y b z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hb : Γ ⊢[PRAAx] le (num 9) b)
    (h : Γ ⊢[PRAAx] subgroup S index V M J d y z)
    (cap : Γ ⊢[PRAAx] arithmetic S index V M J L d y b z) :
    Γ ⊢[PRAAx] deviation_test S M d y b :=
  identity_of_bessel S index V M J L d y b z hd hj h
    (region_of_moment _ _ _ _ _ _ _ _ hb cap)

theorem identity_mem (S : PTm 3) (index V : PTm 2) (M J L d y b z : PTm n)
    (max : Maximal Consistent Ω)
    (hd : le one d ∈ Ω) (hj : le one J ∈ Ω) (hb : le (num 9) b ∈ Ω)
    (h : ∀ g : PTm n, lt g J ∈ Ω → covariance S index V M d y z g ∈ Ω)
    (cap : arithmetic S index V M J L d y b z ∈ Ω) :
    deviation_test S M d y b ∈ Ω := by
  have e := subgroup_of_instances S index V M J d y z max h
  let Δ := [le one d,le one J,le (num 9) b,
    subgroup S index V M J d y z,arithmetic S index V M J L d y b z]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,hd,hj,hb,e,cap])
    (identity_of_moment S index V M J L d y b z (get 0) (get 1) (get 2) (get 3) (get 4))

#print axioms identity_of_moment
#print axioms identity_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
