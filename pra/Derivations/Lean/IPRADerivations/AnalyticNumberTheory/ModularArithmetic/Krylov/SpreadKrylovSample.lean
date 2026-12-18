import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Krylov.SpreadKrylovMeasured

/-! Compute the reference moments directly by evaluating the
last probe on the original orbit and taking the least residue.
The parameter z is the existing tuple (p,N,L,x). -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (A v : PTm 2) : PTm 2 :=
  let z := var 1
  let u := fstT z
  rem (dot A v (sndT u) (pairT (fstT (sndT z)) z) (pairT (var 0) z)) (fstT u)

def rows (U : PTm 3) : PTm 2 :=
  let s := var 1
  inst3 U (fstT (sndT (sndT s))) (var 0) s

theorem sample_at (A v : PTm 2) (p N L x t : PTm n) :
    let z := args p N L x
    Γ ⊢[PRAAx] inst2 (sample A v) t z ≐ rem (dot A v N (pairT L z) (pairT t z)) p := by
  unfold args
  ipra_eval [sample,subst_dot]

theorem rows_at (U : PTm 3) (p N L x i j : PTm n) :
    let s := pairT i (args p N L x)
    Γ ⊢[PRAAx] inst2 (rows U) j s ≐ inst3 U L j s := by
  unfold args
  ipra_eval [rows]
  exact congrInst3 U (by ipra_pair_simp) (.eqRefl _) (.eqRefl _)

theorem actual_row (U : PTm 3) (p N L x i : PTm n) :
    let s := pairT i (args p N L x)
    Γ ⊢[PRAAx] lastDual (rows U) U N L s s := by
  intro s
  unfold lastDual s
  ipra_enter [hj] using [subst_args]
  exact rows_at _ _ _ _ _ _ _

theorem sample_moments (A v : PTm 2) (p N L x : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] moments A v (sample A v) p N L (args p N L x) := by
  unfold moments
  ipra_enter [ht] with [hp] using [subst_args,subst_dot]
  exact ((congrAp2 remF (sample_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (Euler.rem_rem hp _)).eqSymm

theorem reference (U X Y : PTm 3) (A v b h d : PTm 2) (p N L x s t : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L (args p N L x))
    (k : Γ ⊢[PRAAx] basisData U X Y v b h d p N L (args p N L x) s)
    (w : Γ ⊢[PRAAx] lastDual A U N L (pairT L (args p N L x)) s)
    (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] inst2 (sample A v) t (args p N L x) ≐ rem (expected d L t s) p :=
  (sample_at _ _ _ _ _ _ _).eqTrans (measured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a k w ht)

theorem reference_tests (U X Y : PTm 3) (A v b h d : PTm 2) (p N L x s : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] lt L N)
    (a : Γ ⊢[PRAAx] columns X v p N L (args p N L x))
    (k : Γ ⊢[PRAAx] basisData U X Y v b h d p N L (args p N L x) s)
    (w : Γ ⊢[PRAAx] lastDual A U N L (pairT L (args p N L x)) s)
    (u : Γ ⊢[PRAAx] units d p L s) :
    Γ ⊢[PRAAx] gcd (inst2 (sample A v) L (args p N L x)) p ≐ one ⋏
      vanishes (sample A v) L (args p N L x) := by
  refine .andI ?_ ?_
  · have e := reference _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a k w (le_refl L)
    exact (congrGcd e (.eqRefl _)).eqTrans (Euler.cop_rem hp (last_unit _ _ _ _ hp u))
  · unfold vanishes
    ipra_enter [ht] with [hp,hn,a,k,w] using [subst_args,subst_columns,subst_basisData,subst_lastDual]
    have e := reference _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hn a k w (le_of_lt ht)
    exact e.eqTrans ((congrAp2 remF (early _ _ _ _ ht) (.eqRefl _)).eqTrans (rem_zero _))

#print axioms reference_tests
#print axioms sample_moments
#print axioms actual_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadKrylov
