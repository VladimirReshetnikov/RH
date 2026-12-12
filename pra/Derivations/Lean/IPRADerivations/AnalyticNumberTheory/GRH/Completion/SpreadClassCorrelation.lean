import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassAction

/-! Evaluate the product group mass by a single sum of correlations.
No separate matrix of conjugacy classes is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalFubini (rowFirst)
open SpreadClassPairing (average meanEnergy term term_at columns orbit_at)
open SpreadGramError (inner mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def read (Y : PTm 2) : PTm 2 := inst2 Y (var 0) (sndT (sndT (var 1)))

theorem read_at (Y : PTm 2) (i G x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (read Y) i (args G x y) ≐ inst2 Y i y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,args G x y] (read Y) ≐ _
  simp only [read,args,subst_inst2,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_inst2]

def entry (Y p : PTm 2) := term (read Y) Y (repack p)

def table (G x y : PTm n) := pairT (args G x y) y

def correlations (Y p : PTm 2) (N G x y : PTm n) := rowFirst (entry Y p) G N (table G x y)

ipra_subst table

theorem entry_at (Y p : PTm 2) (g i G x y : PTm n) :
    Γ ⊢[PRAAx] inst3 (entry Y p) g i (table G x y) ≐
      qmul (point (inst2 Y i y)) (inst2 Y (move p g i x y) y) := by
  refine (term_at _ _ _ _ _ _ _).eqTrans (qmul_congr (point_congr (read_at _ _ _ _ _)) ?_)
  exact (orbit_at _ _ _ _ _ _).eqTrans (congrInst2 _ (repack_at _ _ _ _ _ _ _) (.eqRefl _))

theorem correlation (Y p q r s : PTm 2) (N G x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] action p q r s N G x y) :
    Γ ⊢[PRAAx] meanEnergy Y p N G x y ≐ qmul (weight one one G) (correlations Y p N G x y) := by
  have m := paired Y p q N G x y hg (invariant_of_action Y p q r s N G x y h)
  refine m.eqTrans (Prf.eqTrans ?_ ((columns (read Y) Y (repack p) N G (args G x y) y).eqTrans
    (qmul_congr (.eqRefl _) (GaussianRationalFubini.fubini _ _ _ _).eqSymm)))
  refine inner_eq _ _ _ _ _ _ _ _ _ ?_ (same_mean Y p N G x y)
  unfold matchesAt
  ipra_enter [hi] using [subst_args]
  exact (read_at _ _ _ _ _).eqSymm

#print axioms correlation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
