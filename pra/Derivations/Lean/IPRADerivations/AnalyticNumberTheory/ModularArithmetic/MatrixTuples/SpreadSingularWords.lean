import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCells

/-! A tuple word in the ambient range is determined by the
matrix entries modulo p, first within each place and then
across all the places. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_eq (M : PTm 2) (p N s t x y l : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (e : Γ ⊢[PRAAx] sameMatrix (table M) p N (pairT l (pairT x (args p N s t)))
      (pairT l (pairT y (args p N s t)))) :
    let z := args p N s t
    Γ ⊢[PRAAx] digit (base p N) (inst2 M x z) l ≐ digit (base p N) (inst2 M y z) l := by
  intro z
  let u := digit (base p N) (inst2 M x z) l
  let w := digit (base p N) (inst2 M y z) l
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (N*N)) ⟶
      digit (Syn.shift p) (Syn.shift u) (var 0) ≐ digit (Syn.shift p) (Syn.shift w) (var 0)) := by
    unfold u w z
    ipra_enter [hd] with [hp,hn,e] using [subst_digit,subst_base,subst_args,subst_sameMatrix]
    have pos := Common.pos_of_one_le hn
    have ij := matrix_entry _ _ _ _ _ _ _ e (Division.quo_lt_of_lt_mul pos hd)
      (div_mod_at (x := var 0) pos).andE₂
    exact (at_digit _ _ _ _ _ _ _ _ hp hn).eqSymm.eqTrans (ij.eqTrans (at_digit _ _ _ _ _ _ _ _ hp hn))
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp) (N*N))
  exact SourceCoefficientReductionRadix.eq_of_digits p (N*N) u w (le_trans Common.one_le_two hp)
    (div_mod_at pos).andE₂ (div_mod_at pos).andE₂ (h.allOpen.wk.impE .hyp0)

theorem tuple_eq (M : PTm 2) (p N s t x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (hx : Γ ⊢[PRAAx] lt (inst2 M x (args p N s t)) (volume p N s))
    (hy : Γ ⊢[PRAAx] lt (inst2 M y (args p N s t)) (volume p N s))
    (e : Γ ⊢[PRAAx] sameTuple (table M) p N s (pairT x (args p N s t)) (pairT y (args p N s t))) :
    Γ ⊢[PRAAx] inst2 M x (args p N s t) ≐ inst2 M y (args p N s t) := by
  let u := inst2 M x (args p N s t)
  let w := inst2 M y (args p N s t)
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s) ⟶
      digit (Syn.shift (base p N)) (Syn.shift u) (var 0) ≐
      digit (Syn.shift (base p N)) (Syn.shift w) (var 0)) := by
    unfold u w
    ipra_enter [hl] with [hp,hn,e] using [subst_digit,subst_base,subst_args,subst_sameTuple]
    refine matrix_eq M _ _ _ _ _ _ _ hp hn ?_
    ipra_elim e at (var 0) with [hl] using [sameTuple,subst_sameMatrix]
  have pos := pw_one_le (le_trans Common.one_le_two hp) (N*N)
  exact SourceCoefficientReductionRadix.eq_of_digits (base p N) s u w pos hx hy (h.allOpen.wk.impE .hyp0)

#print axioms matrix_eq
#print axioms tuple_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
