import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExponentialColumn

/-! # Small entries from normalized exponential averages

A different pair of period rows and different error estimates may
be used on each column. Their common residual scale depends only on
the original kernel matrix and the requested accuracy. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open RationalInnerInverse (kernel subst_kernel)
open RationalMatrixAlgebra (smallEntries subst_smallEntries matEq_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {a b C D count u W g I V v Z R A E : PTm 2}
  {J p k Y h x H L T S B m r N t F : PTm n}

def exponentialChecks (a b C D count u W g I V v Z R A E : PTm 2)
    (J p k Y h x H L T S B m r N t F : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let col := fun f => inst2 f (var 0) (Syn.shift x)
    exponentialAt a b C D count u W g I V
      (Syn.shift J) (Syn.shift p) (Syn.shift k) (var 0) (Syn.shift Y) (Syn.shift h) (col v)
      (Syn.shift H) (Syn.shift L) (Syn.shift T) (Syn.shift S) (Syn.shift B)
      (Syn.shift m) (Syn.shift r) (Syn.shift N) (Syn.shift t) (col Z) (col R)
      (col A) (col E) (Syn.shift F))

ipra_subst exponentialChecks [Syn.shift_subst,Syn.subst_shift,subst_exponentialAt,subst_inst2]

theorem small_of_exponential (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (succ F) (two*(two*S)*B))
    (budget : Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*S))))) L)
    (checks : Γ ⊢[PRAAx] exponentialChecks a b C D count u W g I V v Z R A E
      J p k Y h x H L T S B m r N t F) :
    Γ ⊢[PRAAx] smallEntries Y (h*two) k B T := by
  refine small_of_paired ht (matEq_refl _ _ _) ?_
  unfold pairedTolerances
  ipra_enter [hj] with [ht,hl,hk,room,budget] using [subst_pairedAt,subst_smallEntries,
    subst_kernel,PTm.subst_succ,PTm.subst_mul,InductTactics.subst_two]
  exact paired_of_exponential ht hl hj hk room budget (checks.allOpen.wk.impE hj)

#print axioms small_of_exponential

end LeanProofs.IPRA.Analysis.RationalColumnPeak
