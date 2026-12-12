import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveOrbit

/-! Add an auxiliary parameter to every translation program.
Its value can vary across fixers while the action is fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerTranslation

open_ipra
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)
open SpreadResidueReindex (translations)
open SpreadPositiveOrbit (orbit row compatible subst_row subst_compatible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extend (p : PTm 2) : PTm 2 :=
  inst2 p (var 0) (pairT (fstT (var 1)) (fstT (sndT (var 1))))

theorem extend_at (p : PTm 2) (h g y u : PTm n) :
    Γ ⊢[PRAAx] inst2 (extend p) h (pairT g (pairT y u)) ≐ inst2 p h (pairT g y) := by
  change Γ ⊢[PRAAx] Syn.subst ![h,pairT g (pairT y u)] (extend p) ≐ _
  simp only [extend,subst_inst2,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _]

theorem inverse (p inv : PTm 2) (G g y u : PTm n)
    (a : Γ ⊢[PRAAx] boundedLeftInverse p inv G (pairT g y)) :
    Γ ⊢[PRAAx] boundedLeftInverse (extend p) (extend inv) G (pairT g (pairT y u)) := by
  unfold boundedLeftInverse
  ipra_enter [hh]
  have b := a.allOpen.wk.impE hh
  simp only [Syn.shift,subst_pairT] at b
  refine .andI (lt_congr (extend_at p _ _ _ _).eqSymm (.eqRefl _) b.andE₁) ?_
  exact (extend_at inv _ _ _ _).eqTrans
    ((congrInst2 inv (extend_at p _ _ _ _) (.eqRefl _)).eqTrans b.andE₂)

theorem permute (p inv : PTm 2) (G y u : PTm n)
    (a : Γ ⊢[PRAAx] translations p inv G y) :
    Γ ⊢[PRAAx] translations (extend p) (extend inv) G (pairT y u) := by
  unfold translations
  ipra_enter [hg] using [subst_boundedLeftInverse]
  exact inverse p inv _ _ _ _ (a.allOpen.wk.impE hg)

theorem relabel (p D X Y : PTm 2) (G N q y z u : PTm n)
    (a : Γ ⊢[PRAAx] orbit p D X Y G N q y z) :
    Γ ⊢[PRAAx] orbit (extend p) D X Y G N q (pairT y u) z := by
  unfold orbit
  ipra_enter [hg] using [subst_row]
  have b := a.allOpen.wk.impE hg
  unfold row
  ipra_enter [hh] with [b] using [subst_row,subst_compatible]
  ipra_rw [extend_at p] using [subst_compatible]
  ipra_elim b at (var 0) with [hh] using [row,subst_compatible]

#print axioms permute
#print axioms relabel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerTranslation
