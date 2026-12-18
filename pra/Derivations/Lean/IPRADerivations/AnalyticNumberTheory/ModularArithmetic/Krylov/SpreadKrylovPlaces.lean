import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovPlaceMatrices

/-! Multiply the bounds for all places. The local list lengths
may differ. For a global list it is enough to bound its size by
the product of the local lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open SpreadDualVolume (dimension support matrices density subst_dimension subst_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def perPlace (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2) (p r k t s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    matrixList U X R Y A b h d V S ρ v (Syn.shift p)
      (succ (Syn.shift r+Syn.shift r)+Syn.shift k) (Syn.shift r+Syn.shift r) (Syn.shift r)
      (pairT (var 0) (Syn.shift t)) (inst2 B (var 0) (Syn.shift t)))

ipra_subst perPlace [Syn.subst_shift,Syn.shift_subst]

private theorem reorder (a b c d : PTm n) : Γ ⊢[PRAAx] (a*b)*(c*d) ≐ (a*c)*(b*d) := by
  ipra_ring

theorem product_bound (B : PTm 2) (a M s t : PTm n)
    (onePlace : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      le (Syn.shift a*inst2 B (var 0) (Syn.shift t)) (Syn.shift M))) :
    Γ ⊢[PRAAx] le (pw a s*ap2 (prodF B) s t) (pw M s) := by
  ipra_induct_upto s using [subst_ap2]
  · ipra_rw [pw_zero,prod_zero,pw_zero,one_mul]
    exact le_refl _
  · ipra_step [ih,hi] using [subst_ap2]
    have term := onePlace.allOpen.wk2.impE hi
    ipra_rw [pw_succ,pw_succ,LeanProofs.IPRA.prod_succ]
    exact le_congr (reorder _ _ _ _) (.eqRefl _) (Common.mul_le_mul ih term)

theorem count_places (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2) (p r k t s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s) :
    Γ ⊢[PRAAx] le (support p r k s*ap2 (prodF B) s t) (matrices p r k s) := by
  refine product_bound _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_upper,subst_dimension]
  ipra_scope i sh Δ shifting [r,k]
  have h := count_matrices U X R Y A b _ d V S ρ v _ _ _ _ _ hp (l.allOpen.wk.impE hi)
  have dims : Δ ⊢[PRAAx] succ (r'+r')+k' ≐ dimension r' k' := by unfold dimension; ipra_ring
  ipra_rw [dims] at h
  exact h

theorem level_bound (U X R Y : PTm 3) (A b h d V S ρ v B : PTm 2) (p r k t s H G bad : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hs : Γ ⊢[PRAAx] le (two*s) (pred p))
    (l : Γ ⊢[PRAAx] perPlace U X R Y A b h d V S ρ v B p r k t s)
    (size : Γ ⊢[PRAAx] le H (ap2 (prodF B) s t))
    (cover : Γ ⊢[PRAAx] le (matrices p r k s) (G+bad))
    (singular : Γ ⊢[PRAAx] le (pred p*bad) (s*matrices p r k s)) :
    Γ ⊢[PRAAx] le (support p r k s*H) (G*two) :=
  le_trans (mul_le_mul_left _ size) (le_trans
    (count_places U X R Y A b h d V S ρ v B p r k t s hp l)
    (density _ _ _ _ _ hp hs cover singular))

#print axioms count_places
#print axioms level_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
