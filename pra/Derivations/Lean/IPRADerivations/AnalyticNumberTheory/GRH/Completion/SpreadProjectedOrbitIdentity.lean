import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitLoss

/-! The normalized Gram deviation of every ambient translate is the deviation at the identity. Only the discarded energies require a test at an arbitrary translate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same)
open SpreadMatrixCompression (energy subst_energy)
open SpreadGramError (lost subst_lost deviation subst_deviation pythagoras error_of_energy)
open SpreadInducedAction (coisometry subst_coisometry)
open SpreadOrthogonalProjector (gram subst_gram)
open SpreadTranslatedTable (translate subst_translate)
open SpreadTranslateBundle (image subst_image)
open SpreadAmbientPreimage (isometry subst_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open SpreadTranslatedUnitary (action subst_action gram_at)
open SpreadGramError (deviation_at subst_normalized)
open SpreadMatrixCompression (energy_eq)

theorem deviation_same (B C d b h : PTm n)
    (e : Γ ⊢[PRAAx] same B C d d) :
    Γ ⊢[PRAAx] same (deviation B d b h) (deviation C d b h) d d := by
  unfold same
  ipra_enter [hi] with [e] using [subst_deviation,subst_same]
  unfold SpreadMatrixTrace.row
  ipra_enter [hj] with [hi,e] using [subst_deviation,subst_same]
  refine (deviation_at _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (deviation_at _ _ _ _ _ _ hi hj).eqSymm)
  ipra_rw [SpreadMatrixTrace.read e hi hj] using [subst_normalized]

theorem defect_at (S : PTm 3) (p inv U : PTm 2) (G M d y A H h g : PTm n)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (e : Γ ⊢[PRAAx] defect (translate S M d zero y) M d A H h)
    (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] defect (translate S M d g y) M d A H h := by
  have t := energy_eq (deviation_same _ _ d (A*H) (h+h) (gram_at S p inv U G M d y g act hg))
  unfold defect
  ipra_rw [t] using [subst_positive,subst_qsub]
  exact e

def discarded (S : PTm 3) (Q G v M d y w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    missing (Syn.shift Q) (translate S (Syn.shift M) (Syn.shift d) (var 0) (Syn.shift y))
      (Syn.shift v) (Syn.shift M) (Syn.shift d) (Syn.shift w))

ipra_subst discarded [Syn.subst_shift,Syn.shift_subst]

theorem losses_of_action (S : PTm 3) (p inv U : PTm 2) (Q G v M d y A H h w : PTm n)
    (act : Γ ⊢[PRAAx] action S p inv U G M d y)
    (e : Γ ⊢[PRAAx] defect (translate S M d zero y) M d A H h)
    (b : Γ ⊢[PRAAx] discarded S Q G v M d y w) :
    Γ ⊢[PRAAx] losses S Q G v M d y A H h w := by
  unfold losses
  ipra_enter [hg] with [act,e] using [subst_action,subst_defect,subst_translate]
  exact .andI (defect_at S p inv U _ _ _ _ _ _ _ _ act e hg) (b.allOpen.wk.impE hg)

#print axioms deviation_same
#print axioms defect_at
#print axioms losses_of_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
