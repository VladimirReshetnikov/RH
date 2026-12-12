import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAutomorphismList

/-! The ambient group hypotheses follow from finite separation.
Enumerate all isometries between each pair of representatives.
Only off-diagonal emptiness remains to be checked. The diagonal
orders and symmetry tables are computed by the same enumeration. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeparated

open_ipra
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborAtlas (count subst_count)
open SpreadNeighborFiniteGroup (checks metric subst_metric)
open SpreadNeighborShellProgram (Parameters parameters subst_parameters)
open SpreadNeighborIsometryList (size subst_size coverage)
open SpreadNeighborInverseBound (normalize subst_normalize)
open SpreadNeighborAutomorphismList (install represented)
open SpreadNeighborGroup (occurs subst_occurs classifies)
open SpreadNeighborLattice (isometry subst_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def apart (B : Tables) (M N C x s : PTm n) :=
  Fm.all (lt (var 0) (count B.atlas (Syn.shift x)) ⟶
    neg (var 0 ≐ Syn.shift s) ⟶
    size B.forms (Syn.shift M) (Syn.shift N) (Syn.shift C) (pairT (Syn.shift s) (Syn.shift x))
      (pairT (var 0) (Syn.shift x)) ≐ zero)

def separated (B : Tables) (P : Parameters) (L M N C x : PTm n) :=
  parameters P B.size M N C x ⋏ lt zero M ⋏
    Fm.all (lt (var 0) (count B.atlas (Syn.shift x)) ⟶
      metric B.frames B.forms (Syn.shift L) (Syn.shift N) (Syn.shift C) (var 0) (Syn.shift x) ⋏
      apart B (Syn.shift M) (Syn.shift N) (Syn.shift C) (Syn.shift x) (var 0))

ipra_subst apart [Syn.subst_shift,Syn.shift_subst,subst_count,subst_size]
ipra_subst separated [Syn.subst_shift,Syn.shift_subst,subst_parameters,subst_count,subst_metric,subst_apart]

variable {B : Tables} {P : Parameters} {L M N C x s t X Y : PTm n}

theorem at_source (h : Γ ⊢[PRAAx] separated B P L M N C x)
    (hs : Γ ⊢[PRAAx] lt s (count B.atlas x)) :
    Γ ⊢[PRAAx] metric B.frames B.forms L N C s x ⋏ apart B M N C x s := by
  have r := h.andE₂.andE₂
  ipra_elim r at s with [hs] using [subst_count,subst_metric,subst_apart]

theorem identify (h : Γ ⊢[PRAAx] separated B P L M N C x)
    (hs : Γ ⊢[PRAAx] lt s (count B.atlas x)) (ht : Γ ⊢[PRAAx] lt t (count B.atlas x))
    (g : Γ ⊢[PRAAx] isometry B.forms M N (pairT s x) (pairT t x) X Y) :
    Γ ⊢[PRAAx] t ≐ s := by
  have a := at_source h hs
  have r := (coverage h.andE₂.andE₁ a.andE₁ (at_source h ht).andE₁ g).andE₁
  have u := a.andE₂
  ipra_rcases eq_or_ne t s as e | ne with [u,r,ht] using [subst_apart,subst_size]
  · exact e
  · have z : neg (t ≐ s) :: Γ ⊢[PRAAx] size B.forms M N C (pairT s x) (pairT t x) ≐ zero := by
      ipra_elim u at t with [ht,ne] using [subst_count,subst_size]
    exact .botE _ ((OrderTactics.ne_zero_of_one_le (le_trans (Common.one_le_succ _) r)).impE z)

theorem class_test (h : Γ ⊢[PRAAx] separated B P L M N C x)
    (norm : Γ ⊢[PRAAx] normalize Y X N ≐ X) (s t : PTm n) :
    let A := install B P
    Γ ⊢[PRAAx] classifies A.matrices A.atlas A.forms M N x s t X Y := by
  intro A
  ipra_enter [hs,ht,g] with [h,norm] using [subst_separated,subst_normalize,subst_count,subst_isometry,subst_occurs]
  have e := identify h hs ht g
  ipra_rw [e.eqSymm] at g using [subst_isometry]
  have r := represented h.andE₁ h.andE₂.andE₁ (at_source h ht).andE₁ g
  ipra_rw [norm] at r using [subst_occurs]
  exact .andI e r

theorem sufficient (h : Γ ⊢[PRAAx] separated B P L M N C x) :
    let A := install B P
    Γ ⊢[PRAAx] checks A.frames A.matrices A.atlas A.forms L M N C x := by
  intro A
  refine .andI h.andE₂.andE₁ ?_
  ipra_enter [hs] with [h] using [subst_separated,subst_metric,SpreadNeighborFiniteGroup.subst_targets]
  refine .andI (at_source h hs).andE₁ ?_
  ipra_enter [ht,hx,hy,norm] with [h] using [subst_separated,subst_count,subst_normalize,
    SpreadNeighborCodeBound.subst_bound,SpreadNeighborGroup.subst_classifies]
  exact class_test h norm _ _

#print axioms identify
#print axioms sufficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeparated
