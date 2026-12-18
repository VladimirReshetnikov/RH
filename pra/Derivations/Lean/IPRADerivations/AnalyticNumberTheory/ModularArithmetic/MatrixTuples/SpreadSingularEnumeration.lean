import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularPermutation

/-! Enumerate exactly the tuples of matrices that permute
the vector words at every place. Rank and selection are
mutual inverses between these tuples and the survivor indices. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_lt_size sel_rank eqK_ne eq_of_eqK)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allPermute (p N s w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    permutes (Syn.shift p) (Syn.shift N) (Syn.shift w) (var 0))

ipra_subst allPermute [Syn.subst_shift,Syn.shift_subst]

theorem permute_all (p N s w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] regular p N s w) : Γ ⊢[PRAAx] allPermute p N s w := by
  unfold allPermute
  ipra_enter [hl] with [hp,a] using [subst_regular,subst_permutes]
  exact permutation _ _ _ _ hp (by ipra_elim a at (var 0) with [hl] using [regular,subst_regularAt])

theorem retained (p N s w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] allPermute p N s w) :
    Γ ⊢[PRAAx] neg (inst2 (opposite rejects) w (args p N s zero) ≐ zero) := by
  have r : Γ ⊢[PRAAx] regular p N s w := by
    unfold regular
    ipra_enter [hl] with [hp,a] using [subst_allPermute,subst_regularAt]
    refine regular_of_permutation _ _ _ _ hp ?_
    ipra_elim a at (var 0) with [hl] using [allPermute,subst_permutes]
  apply eqK_ne rejects zero
  simpa [inst2] using zero_of_regular _ _ _ zero _ hp r

def survivor (p N s i : PTm n) := inst2 (selected (opposite rejects)) i (args p N s zero)

def index (p N s w : PTm n) := size (opposite rejects) w (args p N s zero)

ipra_subst survivor
ipra_subst index

theorem enumerate (p N s i : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (prime : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i (survivors p N s)) :
    let w := survivor p N s i
    Γ ⊢[PRAAx] lt w (volume p N s) ⋏ allPermute p N s w ⋏ index p N s w ≐ i := by
  intro w
  ipra_rcases selection (opposite rejects) p N s zero i hi as ⟨hw,h,e⟩
  refine .andI hw (.andI (permute_all _ _ _ _ hp ?_) e)
  apply (criterion p N s zero w hp prime).andE₁.impE
  simpa [inst2,w,survivor] using eq_of_eqK rejects zero h

theorem locate_tuple (p N s w : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hw : Γ ⊢[PRAAx] lt w (volume p N s)) (a : Γ ⊢[PRAAx] allPermute p N s w) :
    let i := index p N s w
    Γ ⊢[PRAAx] lt i (survivors p N s) ⋏ survivor p N s i ≐ w := by
  intro i
  have h := retained _ _ _ _ hp a
  exact .andI (rank_lt_size _ hw h) ((selected_at _ _ _ _ _ _).eqTrans (sel_rank _ hw h))

#print axioms permute_all
#print axioms retained
#print axioms enumerate
#print axioms locate_tuple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
