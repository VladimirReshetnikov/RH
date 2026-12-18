import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCount

/-! Use the list of singular tuples in the product bound.
The cover by invertible and singular tuples can overlap. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov
open SpreadDualVolume (dimension matrices support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem count_dimension (A : PTm 3) (v L T : PTm 2) (p r k s z D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] badList A v L T p (dimension r k) s z D) :
    Γ ⊢[PRAAx] le (pred p*D) (s*matrices p r k s) := by
  have dim : Γ ⊢[PRAAx] succ (r+r+k) ≐ dimension r k := by unfold dimension; ipra_ring
  ipra_rw [← dim] at l using [subst_badList]
  have c := count A v L T _ _ _ _ _ hp l
  ipra_rw [dim] at c using [subst_volume]
  exact c

theorem level_of_badList (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2)
    (Z : PTm 3) (w L T : PTm 2) (p r k t s H G z D : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s)
    (size : Γ ⊢[PRAAx] le H (ap2 (prodF B) s t))
    (cover : Γ ⊢[PRAAx] le (matrices p r k s) (G+D))
    (bad : Γ ⊢[PRAAx] badList Z w L T p (dimension r k) s z D) :
    Γ ⊢[PRAAx] le (support p r k s*H) (G*two) :=
  level_bound U X R Y A b h d V S ρ v B p r k t s H G D hp hs l size cover
    (count_dimension Z w L T p r k s z D hp bad)

#print axioms count_dimension
#print axioms level_of_badList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
