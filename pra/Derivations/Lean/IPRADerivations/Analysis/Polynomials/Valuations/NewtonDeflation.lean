import IPRADerivations.Analysis.Polynomials.Valuations.GaussValuationSpecialization
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.SubstCommand

/-!
# Synthetic division lowers the last minimizing index

Suppose P = b + (X−y)Q, v(y) ≥ ρ. Use the coefficient valuations
uᵢ = v(Pᵢ) + iρ and wᵢ = v(Qᵢ) + (i+1)ρ, with a common additive
offset allowed. Only local ultrametric inequalities enter the argument.
If v(b) is above min u then min w ≤ min u and the last minimizer
moves strictly left. This handles coefficient ties without factoring P.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.NewtonDeflation

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {i m x y b u v z : PTm n}

def neighbors (f g : PTm 2) (x y i : PTm n) :=
  valLE (valMin (inst2 g i y) (inst2 g (succ i) y)) (inst2 f (succ i) x) ⋏
  valLE (valMin (inst2 f (succ i) x) (inst2 g (succ i) y)) (inst2 g i y)
ipra_subst neighbors [subst_valLE,subst_valMin,subst_inst2]

/-- The quotient is padded with at least one zero coefficient at the top. -/
def step (f g : PTm 2) (m x y b : PTm n) :=
  valLE (valMin (inst2 g zero y) b) (inst2 f zero x) ⋏
  valIsInf (inst2 g (pred m) y) ⋏
  Fm.all (lt (succ (var 0)) (Syn.shift m) ⟶
    neighbors f g (Syn.shift x) (Syn.shift y) (var 0))
ipra_subst step [subst_valLE,subst_valMin,subst_inst2,subst_valIsInf,subst_neighbors,Syn.subst_shift,Syn.shift_subst]

theorem neighbor_at (s : Γ ⊢[PRAAx] step f g m x y b)
    (hi : Γ ⊢[PRAAx] lt (succ i) m) :
    Γ ⊢[PRAAx] neighbors f g x y i := by
  ipra_specialize s.andE₂.andE₂ at i as h with [hi] using [subst_neighbors]
  exact h

private theorem lower_at (s : Γ ⊢[PRAAx] step f g m x y b)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] valLE (valMin (valMinOver g m y) b) (inst2 f i x) := by
  ipra_cases (zero_or_succ i) as [h0,hs] with [s,hi]
  · ipra_rw [h0] at hi using [subst_lt]
    ipra_rw [h0] using [subst_valLE,subst_inst2]
    exact valLE_trans (valMin_mono (valMinOver_le g y hi) (valLE_refl _)) s.andE₁
  · have h := lt_congr hs (.eqRefl _) hi
    ipra_rw [hs] using [subst_valLE,subst_inst2]
    exact valLE_trans (valMin_le_left _ _)
      (valLE_trans (valLE_min (valMinOver_le g y (lt_of_le_of_lt (le_succ_self _) h))
        (valMinOver_le g y h)) (neighbor_at s h).andE₁)

private theorem force_left (e : Γ ⊢[PRAAx] valLE (valMin u v) z)
    (h : Γ ⊢[PRAAx] valLT z v) : Γ ⊢[PRAAx] valLE u z :=
  valLE_congr (valEq_of_eq (valMin_eq_of_lt e h)) (valEq_refl _) e

theorem lower (s : Γ ⊢[PRAAx] step f g m x y b)
    (high : Γ ⊢[PRAAx] valLT (valMinOver f m x) b) :
    Γ ⊢[PRAAx] valLE (valMinOver g m y) (valMinOver f m x) := by
  refine force_left (valMinOver_ge f x ?_) high
  ipra_enter [hi] with [s] using [subst_step,subst_valLE,subst_inst2,subst_valMin,subst_valMinOver]
  exact lower_at s hi

private theorem interior (s : Γ ⊢[PRAAx] step f g m x y b)
    (hi : Γ ⊢[PRAAx] lt i m) (fin : Γ ⊢[PRAAx] valIsFin (inst2 g i y)) :
    Γ ⊢[PRAAx] lt (succ i) m := by
  ipra_cases (lt_or_eq_of_le hi) as [ok,last] with [s,fin]
  · exact ok
  · have e := (congrPred last).eqSymm.eqTrans (pred_succ _)
    have h := s.andE₂.andE₁
    ipra_rw [e] at h using [subst_inst2,subst_valIsInf]
    exact (valIsFin_and_valIsInf_absurd fin h).botE _

theorem decrease (hm : Γ ⊢[PRAAx] le one m) (s : Γ ⊢[PRAAx] step f g m x y b)
    (high : Γ ⊢[PRAAx] valLT (valMinOver f m x) b) :
    Γ ⊢[PRAAx] valLE (valMinOver g m y) (valMinOver f m x) ⋏
      lt (valArgminLast g m y) (valArgminLast f m x) := by
  have lo := lower s high
  have hit := valLE_trans (valMinOver_eq_valArgminLast g y hm).andE₂ lo
  have hi := interior s (valArgminLast_lt g y hm)
    (valIsFin_of_valLE_fin hit (valIsFin_of_valLT high))
  have a := force_left (neighbor_at s hi).andE₂ (valArgminLast_strict_after g y (le_refl _) hi)
  have d := valLE_trans a (valLE_trans hit (valMinOver_eq_valArgminLast f x hm).andE₁)
  refine .andI lo ?_
  ipra_cases (lt_or_le (valArgminLast f m x) (succ (valArgminLast g m y))) as [bad,ok] with [hi,d]
  · exact (valLE_and_valLT_absurd d (valArgminLast_strict_after f x bad hi)).botE _
  · exact ok

#print axioms lower
#print axioms decrease

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.NewtonDeflation
