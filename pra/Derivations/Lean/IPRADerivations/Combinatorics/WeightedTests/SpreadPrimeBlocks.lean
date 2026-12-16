import IPRADerivations.Combinatorics.WeightedTests.SpreadPrimeKernel
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorMask

/-! # The computed open test detects trivial kernels at all widths -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GRH.SpreadMinorUnion (mask passes open_of_passes passes_of_open)
open GRH.SpreadFixerAbsorption (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K Q length : PTm 2} {q k s z m t : PTm n}

def trivial (K : PTm 2) (q k s z : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    le one (inst2 K (Syn.shift s) (pairT (var 0) (Syn.shift z))) ⟶ var 0 ≐ zero)

ipra_subst trivial [Syn.subst_shift,Syn.shift_subst]

theorem trivial_of_pass (hp : Γ ⊢[PRAAx] prime q) (st : Γ ⊢[PRAAx] stable K q k s z)
    (pass : Γ ⊢[PRAAx] failed K q k s z ≐ zero) :
    Γ ⊢[PRAAx] trivial K q k s z := by
  unfold trivial
  ipra_enter [hv,hk] with [hp,st,pass] using [Fermat.subst_prime,subst_stable,
    subst_failed,subst_inst2,subst_pairT]
  exact trivial_kernel hp st pass hv hk

theorem pass_of_trivial (h : Γ ⊢[PRAAx] trivial K q k s z) :
    Γ ⊢[PRAAx] failed K q k s z ≐ zero := by
  refine .orE (eq_or_ne _ _) .hyp0 (.botE _ ?_)
  have e := nonzero_witness (K := K) (q := q) (k := k) (s := s) (z := z)
    (Γ := neg (failed K q k s z ≐ zero) :: Γ) .hyp0
  refine e.andE₁.impE ?_
  ipra_elim h.wk at (sndT (findPivot K q k s z)) with [e.andE₂.andE₁,e.andE₂.andE₂]
    using [trivial,subst_inst2,subst_pairT]

def regular (K : PTm 2) (q m s t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    trivial K (Syn.shift q) (var 0) (Syn.shift s) (pairT (var 0) (Syn.shift t)))

def stableBlocks (K : PTm 2) (q m s t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    stable K (Syn.shift q) (var 0) (Syn.shift s) (pairT (var 0) (Syn.shift t)))

ipra_subst regular [Syn.subst_shift,Syn.shift_subst]
ipra_subst stableBlocks [Syn.subst_shift,Syn.shift_subst]

theorem regular_of_open (hp : Γ ⊢[PRAAx] prime q)
    (size : Γ ⊢[PRAAx] inst2 length zero t ≐ m) (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (st : Γ ⊢[PRAAx] stableBlocks K q m s t)
    (op : Γ ⊢[PRAAx] neg (inst2 (remainder (mask (bad K Q) length)) s t ≐ zero)) :
    Γ ⊢[PRAAx] regular K q m s t := by
  have h := passes_of_open size op
  unfold regular
  ipra_enter [hl] with [hp,read] using [Fermat.subst_prime,subst_inst2,subst_trivial]
  refine trivial_of_pass hp (st.allOpen.wk.impE hl) ?_
  have e := h.allOpen.wk.impE hl
  ipra_rw [← read] using [subst_failed]
  exact (bad_at K Q _ _ _).eqSymm.eqTrans e

theorem open_of_regular (size : Γ ⊢[PRAAx] inst2 length zero t ≐ m)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] regular K q m s t) :
    Γ ⊢[PRAAx] inst2 (remainder (mask (bad K Q) length)) s t ≐ one := by
  refine open_of_passes size ?_
  unfold passes
  ipra_enter [hl] with [read] using [subst_inst2,subst_pairT]
  refine (bad_at _ _ _ _ _).eqTrans ?_
  ipra_rw [read] using [subst_failed]
  exact pass_of_trivial (h.allOpen.wk.impE hl)

#print axioms regular_of_open
#print axioms open_of_regular

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
