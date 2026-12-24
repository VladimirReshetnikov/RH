import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiPrimeProducts

/-! # Forming all Jacobi products from a fixed array of labels

The row indices j and t only change the mask. The arrays of
residue representatives and prime labels are fixed. An omitted
factor uses the label of zero, which may have a nonzero code. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorData (q h M a w : PTm n) := pairT q (pairT h (pairT M (pairT a w)))
ipra_subst factorData [subst_pairT]

def chooseFactor (X D : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let t := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let q := fstT z
  let h := fstT (sndT z)
  let M := fstT (sndT (sndT z))
  let s := sndT (sndT (sndT z))
  let bit := primeMask q h M j t (var 0)
  bit * inst2 X (var 0) (fstT s) + monus one bit * inst2 D zero (sndT s)

theorem choose_at (X D : PTm 2) (q h M j t u a w : PTm n) :
    let bit := primeMask q h M j t u
    Γ ⊢[PRAAx] inst2 (chooseFactor X D) u (pairT j (pairT t (factorData q h M a w))) ≐
      bit * inst2 X u a + monus one bit * inst2 D zero w := by
  intro bit
  unfold bit
  ipra_eval! [chooseFactor,factorData,subst_inst2,subst_primeMask]

theorem omitted_factor (X D : PTm 2) (a w : PTm n) {q h M j t u : PTm n}
    (off : Γ ⊢[PRAAx] primeMask q h M j t u ≐ zero) :
    Γ ⊢[PRAAx] inst2 (chooseFactor X D) u (pairT j (pairT t (factorData q h M a w))) ≐
      inst2 D zero w := by
  refine (choose_at X D q h M j t u a w).eqTrans ?_
  ipra_rw [off,monus_zero]
  ipra_ring

theorem chosen_factor (X D : PTm 2) (a w : PTm n) {q h M j t u : PTm n}
    (on : Γ ⊢[PRAAx] primeMask q h M j t u ≐ one) :
    Γ ⊢[PRAAx] inst2 (chooseFactor X D) u (pairT j (pairT t (factorData q h M a w))) ≐
      inst2 X u a := by
  refine (choose_at X D q h M j t u a w).eqTrans ?_
  ipra_rw [on,monus_self]
  ipra_ring

def fixedProducts (V : PTm 2) (op : PTm 3) (C G : PTm 2) : ProductLabels :=
  ⟨V,op,chooseFactor C zero,chooseFactor G V⟩

#print axioms subst_factorData
#print axioms choose_at
#print axioms omitted_factor
#print axioms chosen_factor

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
