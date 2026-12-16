import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerCardinality
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorUnion

/-! # Charge a covered set by tests for membership in finite kernels

The weights are arbitrary natural numbers. A failing test must admit
at least `q` witnesses. Bounds for individual witnesses suffice after
summing over them and charging the test against the total mass. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget
  (admissible subst_admissible field charge reserve allowance)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (covers union paid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular
  (rank_drop estimates bound)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (subst_total)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (small)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueCount (restrict)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelTest (w K bad : PTm 2) (G b q k y u l : PTm n) :=
  rank_drop K bad G (pw q l) q (pairT l u) ⋏
    estimates w K G (pw q l) (pw q l) y (pairT l u)
      (reserve b k l * allowance b k (ap2 (sumF w) G y))

def kernelTests (w K bad : PTm 2) (G b q k m y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ kernelTest w K bad (Syn.shift G)
    (Syn.shift b) (Syn.shift q) (Syn.shift k) (Syn.shift y) (Syn.shift u) (var 0))

ipra_subst kernelTest
ipra_subst kernelTests [Syn.shift_subst,Syn.subst_shift]

theorem paid_of_kernels {w K bad : PTm 2} {G b q k m r y u : PTm n}
    (adm : Γ ⊢[PRAAx] admissible b q k m r)
    (tests : Γ ⊢[PRAAx] kernelTests w K bad G b q k m y u) :
    Γ ⊢[PRAAx] paid w bad G m b y u (ap2 (sumF w) G y) := by
  unfold paid
  ipra_enter [hl] with [adm] using [subst_admissible,subst_total]
  have test := tests.allOpen.wk.impE hl
  have hq := le_trans Common.one_le_two (field _ _ _ _ _ adm).andE₂
  refine charge _ _ _ _ _ _ _ _ adm hl ?_
  exact bound _ _ _ _ _ _ _ _ _ (pw_one_le hq _) test.andE₁ test.andE₂

theorem small_of_kernels {w f K bad closed : PTm 2} {G b q k m r y z i u : PTm n}
    (adm : Γ ⊢[PRAAx] admissible b q k m r)
    (cover : Γ ⊢[PRAAx] covers bad closed G m u)
    (tests : Γ ⊢[PRAAx] kernelTests (restrict w f) K bad G b q k m (pairT y (pairT i z)) u) :
    Γ ⊢[PRAAx] small w f closed G b y z i u := by
  exact union _ _ _ _ _ _ _ _ _ _ _ _ adm cover (paid_of_kernels adm tests)

#print axioms small_of_kernels

end LeanProofs.IPRA.Combinatorics.WeightedTests
