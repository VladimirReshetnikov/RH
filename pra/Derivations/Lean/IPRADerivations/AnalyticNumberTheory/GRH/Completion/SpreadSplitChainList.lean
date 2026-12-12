import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainItem

/-! At each dual test bound the actual tally by the product
of the local lengths. With the matrix checks at each place
this gives the counts used in the character calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension subst_dimension)
open SpreadKrylov (matrixItem columns reverseRows lastDual fixedLast intertwines composes
  firstWord placeKey rows word separatesAt subst_matrixItem subst_matrixList)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

variable (c : ChainList)

def localTest (p r k s d l z : PTm n) :=
  let t := pairT (Syn.shift d) (Syn.shift z)
  let B := inst2 c.localSize (Syn.shift l) t
  Fm.all (lt (var 0) B ⟶ c.item (Syn.shift p) (Syn.shift r) (Syn.shift k)
    (Syn.shift s) (Syn.shift d) (Syn.shift l) (pairT (Syn.shift l) t) B (var 0))

def checks (p r k s d z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ c.localTest (Syn.shift p) (Syn.shift r) (Syn.shift k)
    (Syn.shift s) (Syn.shift d) (var 0) (Syn.shift z)) ⋏
  le (inst2 c.counts.size d z) (ap2 (prodF c.localSize) s (pairT d z))

def tests (p r k s D z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ c.checks (Syn.shift p) (Syn.shift r) (Syn.shift k)
    (Syn.shift s) (var 0) (Syn.shift z))

ipra_subst localTest [Syn.subst_shift,Syn.shift_subst]
ipra_subst checks [Syn.subst_shift,Syn.shift_subst,subst_ap2]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem matrix_list (p r k s d l z : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hl : Γ ⊢[PRAAx] lt l s) (h : Γ ⊢[PRAAx] c.localTest p r k s d l z) :
    let m := c.counts
    Γ ⊢[PRAAx] SpreadKrylov.matrixList m.U m.X m.R m.Y m.A m.b m.h m.d m.V m.S m.ρ m.v
      p (succ (r+r)+k) (r+r) r (pairT l (pairT d z)) (inst2 c.localSize l (pairT d z)) := by
  have dim : Γ ⊢[PRAAx] succ (r+r)+k ≐ dimension r k := by unfold dimension; ipra_ring
  ipra_rw [dim] using [subst_matrixList]
  unfold SpreadKrylov.matrixList
  ipra_enter [hi] with [pr,hl] using [Fermat.subst_prime,subst_dimension,subst_matrixItem]
  exact c.matrix_item _ _ _ _ _ _ _ _ _ pr hl (h.allOpen.wk.impE hi)

theorem basis_test (p r k s d z : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] c.checks p r k s d z) :
    Γ ⊢[PRAAx] c.counts.basisTest p r k s d z := by
  refine .andI ?_ h.andE₂
  unfold SpreadKrylov.perPlace
  ipra_enter [hl] with [pr] using [Fermat.subst_prime,subst_matrixList]
  exact c.matrix_list _ _ _ _ _ _ _ pr hl (h.andE₁.allOpen.wk.impE hl)

theorem count_tests (p r k s D z : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    Γ ⊢[PRAAx] c.counts.tests p r k s D z := by
  unfold Counts.tests
  ipra_enter [hd] with [pr] using [Fermat.subst_prime,Counts.subst_basisTest]
  exact c.basis_test _ _ _ _ _ _ pr (h.allOpen.wk.impE hd)

#print axioms matrix_list
#print axioms count_tests

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
