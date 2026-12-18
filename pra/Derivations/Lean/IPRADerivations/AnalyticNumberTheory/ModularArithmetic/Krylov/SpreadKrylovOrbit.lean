import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovSample

/-! Read an orbit in the new basis directly from the old columns.
The two keys for the reference and the individual basis have the
same original parameter. Only the initial column needs a test. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbit (U : PTm 3) (v : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  let z := sndT x
  dot (rowB U) v (sndT (fstT z)) (pairT (var 0) x) (pairT (fstT (var 1)) z)

def starts (U : PTm 3) (v : PTm 2) (p N z x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rem (dot (rowB U) v (Syn.shift N) (pairT (var 0) (Syn.shift x))
      (pairT zero (Syn.shift z))) (Syn.shift p) ≐ rem (eqb zero (var 0)) (Syn.shift p))

ipra_subst starts [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem orbit_at (U : PTm 3) (v : PTm 2) (p N L q a t i : PTm n) :
    let z := args p N L q
    let x := pairT a z
    Γ ⊢[PRAAx] inst2 (orbit U v) i (pairT t x) ≐
      dot (rowB U) v N (pairT i x) (pairT t z) := by
  unfold args
  ipra_eval [orbit,subst_dot]

theorem orbit_coordinates (U : PTm 3) (v : PTm 2) (p N L q a : PTm n) :
    let z := args p N L q
    Γ ⊢[PRAAx] coordinates U v (orbit U v) p N L z (pairT a z) := by
  unfold coordinates
  ipra_enter [ht] using [subst_args,subst_image]
  unfold image
  ipra_enter [hi] using [subst_args,subst_dot]
  exact congrAp2 remF (orbit_at _ _ _ _ _ _ _ _ _) (.eqRefl _)

theorem orbit_leading (U : PTm 3) (v h d : PTm 2) (p N L q a : PTm n)
    (init : Γ ⊢[PRAAx] starts U v p N (args p N L q) (pairT a (args p N L q))) :
    Γ ⊢[PRAAx] leading (orbit U v) h d p N (pairT a (args p N L q)) zero := by
  unfold leading
  ipra_enter [hi,hLevel] using [subst_args]
  ipra_rw [orbit_at,prod_zero,mul_comm,one_mul] using [subst_dot]
  simpa only [Syn.shift,subst_pairT,subst_args] using init.allOpen.wk2.impE hi

#print axioms orbit_coordinates
#print axioms orbit_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
