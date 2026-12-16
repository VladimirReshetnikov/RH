import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueAxes
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMean
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueSingular

/-! Weighted singular-matrix estimate from the finite residue data.

The two test spaces have M points, including zero. N bounds the
ambient orbit labels, R² ≥ N, and q is the field cardinality. The
inputs are finite equalities and inequalities for the action,
stabilizers, linear-form counts and left-kernel sizes. This version
uses no complex additive characters or irrational square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueDeterminant

open_ipra
open SpreadResidueReindex (translations subst_translations)
open SpreadResidueAxes (off pointwise subst_off subst_limit subst_query)
open SpreadResidueCount (regular total)
open SpreadResidueMean (array bounded mean subst_bounded)
open SpreadResidueSingular (rank_drop estimates at_vector subst_at_vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def line (V : ZB3) (p w D X Y K : PTm 2) (G M N q L x u z H y : PTm n) : Fm PTm n :=
  regular (array D X Y) K G M q (pairT y z) ⋏
    .all (lt (var 0) (Syn.shift M) ⟶ off V p w D X Y
      (Syn.shift G) (Syn.shift N) (Syn.shift q) (Syn.shift L)
      (Syn.shift x) (Syn.shift u) (Syn.shift z) (Syn.shift H) (Syn.shift y) (var 0))

def tests (V : ZB3) (p w D X Y K : PTm 2) (G M N q L x u z H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ line V p w D X Y K
    (Syn.shift G) (Syn.shift M) (Syn.shift N) (Syn.shift q) (Syn.shift L)
    (Syn.shift x) (Syn.shift u) (Syn.shift z) (Syn.shift H) (var 0))

ipra_subst line [Syn.subst_shift,Syn.shift_subst]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem line_bound (V : ZB3) (p inv w D X Y K : PTm 2) (G M N q R L x u z H y : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le two q) (hL : Γ ⊢[PRAAx] le one L)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] line V p w D X Y K G M N q L x u z H y) :
    Γ ⊢[PRAAx] at_vector w K G M u z (R*H) y := by
  have hp := le_congr (.eqRefl _) (Common.pos_of_two_le hq) hq
  have hq' : Γ ⊢[PRAAx] le one q := by ipra_le! with [hq]
  refine mean _ _ _ _ _ _ _ _ _ _ _ _ (by ipra_le sl hp) hM a.andE₁ ?_
  unfold bounded
  ipra_enter [hv] with [hG,hq',hL,hR,hN,perm] using
    [SpreadResidueOrbit.subst_hits,subst_limit,subst_query,subst_translations]
  exact pointwise V p inv w D X Y _ _ _ _ _ _ _ _ _ _ _
    hG hq' hL hR hN perm (a.andE₂.allOpen.wk.impE hv)

theorem singular_mass (V : ZB3) (p inv w D X Y K bad : PTm 2) (G M N q R L x u z H : PTm n)
    (hG : Γ ⊢[PRAAx] le one G) (hM : Γ ⊢[PRAAx] le one M)
    (hq : Γ ⊢[PRAAx] le two q) (hL : Γ ⊢[PRAAx] le one L)
    (hR : Γ ⊢[PRAAx] le one R) (hN : Γ ⊢[PRAAx] le N (R*R))
    (perm : Γ ⊢[PRAAx] translations p inv G u)
    (a : Γ ⊢[PRAAx] tests V p w D X Y K G M N q L x u z H)
    (r : Γ ⊢[PRAAx] rank_drop K bad G M q z) :
    Γ ⊢[PRAAx] le (q*total w bad G u z) (two*ap2 (sumF w) G u + M*(R*H)) := by
  refine SpreadResidueSingular.bound w K bad _ _ _ _ _ _ hM r ?_
  unfold estimates
  ipra_enter [hy] with [hG,hM,hq,hL,hR,hN,perm] using [subst_at_vector,subst_translations]
  exact line_bound V p inv w D X Y K _ _ _ _ _ _ _ _ _ _ _
    hG hM hq hL hR hN perm (a.allOpen.wk.impE hy)

#print axioms singular_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueDeterminant
