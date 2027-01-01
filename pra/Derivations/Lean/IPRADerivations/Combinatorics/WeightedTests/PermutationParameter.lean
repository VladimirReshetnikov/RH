import IPRADerivations.Combinatorics.WeightedTests.SpreadMassFibers
import IPRADerivations.Core.Descent
import IPRADerivations.Core.Permutation

/-! # Keeping a permutation fixed as an auxiliary parameter varies

The first parameter selects the permutation. The second is available
to the summand or factor being permuted. An index-only program is
independent of both parameters. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Permutation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.PairedSum (fstB inst2_fstB sndB inst2_sndB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {σ τ : PTm 2} {N J v : PTm n}

theorem covers_fstB (z : PTm n) (h : Γ ⊢[PRAAx] covers σ N J v) :
    Γ ⊢[PRAAx] covers (fstB σ) N J (pairT v z) := by
  unfold covers
  ipra_enter [hi]
  rw [inst2_fstB]
  ipra_rw [fst_pair] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem invAll_fstB (z : PTm n) (h : Γ ⊢[PRAAx] invAll σ τ N v) :
    Γ ⊢[PRAAx] invAll (fstB σ) (fstB τ) N (pairT v z) := by
  unfold invAll
  ipra_enter [hi]
  simp only [inst2_fstB]
  ipra_rw [fst_pair] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem invAll_sndB (z : PTm n) (h : Γ ⊢[PRAAx] invAll σ τ N v) :
    Γ ⊢[PRAAx] invAll (sndB σ) (sndB τ) N (pairT z v) := by
  unfold invAll
  ipra_enter [hi]
  simp only [inst2_sndB]
  ipra_rw [snd_pair] using [subst_inst2]
  exact h.allOpen.wk.impE hi

theorem retAll_fstB (z : PTm n) (h : Γ ⊢[PRAAx] retAll σ τ N v) :
    Γ ⊢[PRAAx] retAll (fstB σ) (fstB τ) N (pairT v z) := by
  unfold retAll
  ipra_enter [hi]
  simp only [inst2_fstB]
  ipra_rw [fst_pair] using [subst_inst2]
  exact h.allOpen.wk.impE hi

def indexOnly (s : PTm 1) : PTm 2 := inst1 s (var 0)

theorem indexOnly_at (s : PTm 1) (i v : PTm n) :
    inst2 (indexOnly s) i v = inst1 s i := by
  simp only [indexOnly,inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero]

variable {s t : PTm 1}

theorem covers_indexOnly (v : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ lt (inst1 s (var 0)) (Syn.shift J))) :
    Γ ⊢[PRAAx] covers (indexOnly s) N J v := by
  simpa only [covers,indexOnly_at] using h

theorem invAll_indexOnly (v : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (lt (inst1 t (var 0)) (Syn.shift N) ⋏ (inst1 s (inst1 t (var 0)) ≐ var 0)))) :
    Γ ⊢[PRAAx] invAll (indexOnly s) (indexOnly t) N v := by
  simpa only [invAll,indexOnly_at] using h

theorem retAll_indexOnly (v : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst1 t (inst1 s (var 0)) ≐ var 0)) :
    Γ ⊢[PRAAx] retAll (indexOnly s) (indexOnly t) N v := by
  simpa only [retAll,indexOnly_at] using h

#print axioms covers_fstB
#print axioms invAll_fstB
#print axioms invAll_sndB
#print axioms retAll_fstB
#print axioms indexOnly_at
#print axioms covers_indexOnly
#print axioms invAll_indexOnly
#print axioms retAll_indexOnly

end LeanProofs.IPRA.Permutation
