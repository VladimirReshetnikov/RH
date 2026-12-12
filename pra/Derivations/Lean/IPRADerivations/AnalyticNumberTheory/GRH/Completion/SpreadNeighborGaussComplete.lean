import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussScale

/-! Install all three clocks of the complete-sum model directly
from its scalar inputs. The remaining channel data are the shift
permutation, the stationary covering and the affine comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)}

def complete (Z : Panel) (T V E : PTm 2) (K f L d q : PTm 1) : Model :=
  let N := pw q d
  let W := pointScale K f L d q
  ⟨Z,T,V,E,N,W,N*(L*W)+N*L*W⟩

theorem complete_test (Z : Panel) (T V E U R F G : PTm 2)
    (K f L d q : PTm 1) (x r : PTm n) :
    let m := inst1 q x
    let k := inst1 K x
    let j := inst1 f x
    let b := inst1 L x
    let t := inst1 d x
    let N := pw m t
    let W := pointScale k j b t m
    (Γ ⊢[PRAAx] le two m) →
    (Γ ⊢[PRAAx] le m (succ k)) →
    (Γ ⊢[PRAAx] le (r+(two*j+num 7)) t) →
    (Γ ⊢[PRAAx] translations T V N x) →
    (Γ ⊢[PRAAx] covers E U R N (pw m r) x) →
    (Γ ⊢[PRAAx] affine T E F G Z N x W (b*W) (N*b*W)) →
    (Γ ⊢[PRAAx] (complete Z T V E K f L d q).tests (pw m (j+num 3)) (common k j b t) x) := by
  intro m k j b t N W hq cut gap perm cover fit
  let A := complete Z T V E K f L d q
  have size : inst1 A.volume x = N := by
    simp only [A,complete,N,m,t,inst1,subst_ap2]
  have unitSize : inst1 A.scale x = W := by
    simp only [A,complete,W,m,k,j,b,t,inst1,subst_pointScale]
  have error : inst1 A.error x = N*(b*W)+N*b*W := by
    simp only [A,complete,N,W,m,k,j,b,t,inst1,PTm.subst_add,PTm.subst_mul,
      subst_ap2,subst_pointScale]
  have paid := scale_paid k j b t m (le_trans Common.one_le_two hq) cut
  have a := A.of_rank U R F G m j t r (common k j b t) x b hq gap (by rw [size]; exact .eqRefl _)
  dsimp only at a
  rw [size,unitSize,error] at a
  exact a (.eqRefl _) paid.andE₁ (le_congr (.eqRefl _) paid.andE₂ (le_refl _)) perm cover fit

#print axioms complete_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
