import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitMotion

/-! Use bounded search for the first support word on which the
two functionals disagree. Translate by its multiples to cancel
the actual row. The same translations serve all dual pairs and
all group elements. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Foundations.BoundedReflection (all_fail)
open LeanProofs.IPRA.Search (mu)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directions (A L X P Q : PTm 2) (p N s V z d g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift V) ⟶
    direction A L X P Q (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift V)
      (Syn.shift z) (Syn.shift d) (Syn.shift g) (var 0))

def translations (A L X P Q : PTm 2) (p N s V z D G : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶ Fm.all (lt (var 0) (Syn.shift (Syn.shift G)) ⟶
    directions A L X P Q (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
      (Syn.shift (Syn.shift s)) (Syn.shift (Syn.shift V)) (Syn.shift (Syn.shift z)) (var 1) (var 0)))

ipra_subst directions [Syn.subst_shift,Syn.shift_subst]
ipra_subst translations [Syn.subst_shift,Syn.shift_subst]

theorem cancels_of_directions (A L X P Q : PTm 2) (p N s V z d g : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] directions A L X P Q p N s V z d g) :
    Γ ⊢[PRAAx] cancels A L X V d g (data p N s z) := by
  unfold cancels
  ipra_enter [bad] with [f,h]
  let k := mu (checkAt A L X) V (pairT d (pairT g (data p N s z)))
  ipra_obtain ⟨small,miss⟩ := all_fail (checkAt A L X) bad
  ipra_specialize h at k as move with [small] using [directions,subst_direction]
  refine direction_zero A L X P Q p N s V z d g k f ?_ move
  exact .impI ((nz_of_one ((check_at A L X p N s z d g k).eqTrans
    (eqb_of_eq .hyp0))).impE miss.wk)

theorem completeAt_of_directions (A L X P Q : PTm 2) (p N s V z d G : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift G) ⟶
      directions A L X P Q (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift V)
        (Syn.shift z) (Syn.shift d) (var 0))) :
    Γ ⊢[PRAAx] completeAt A L X V G d (data p N s z) := by
  unfold completeAt
  ipra_enter [hg] with [f] using [subst_field,subst_data]
  exact cancels_of_directions A L X P Q _ _ _ _ _ _ _ f (h.allOpen.wk.impE hg)

theorem complete_of_translations (A L X P Q : PTm 2) (p N s V z D G : PTm n)
    (f : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] translations A L X P Q p N s V z D G) :
    Γ ⊢[PRAAx] complete A L X V G D (data p N s z) := by
  unfold complete
  ipra_enter [hd] with [f] using [subst_field,subst_data,subst_completeAt]
  exact completeAt_of_directions A L X P Q _ _ _ _ _ _ _ f (h.allOpen.wk.impE hd)

#print axioms cancels_of_directions
#print axioms complete_of_translations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
