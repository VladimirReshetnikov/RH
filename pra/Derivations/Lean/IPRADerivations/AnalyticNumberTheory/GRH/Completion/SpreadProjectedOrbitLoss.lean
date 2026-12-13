import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadAggregateOrbitRaw

/-! Separate the normalized deviation of the original Gram matrix from the energy lost under compression. A small lost energy suffices even when some entire directions disappear. -/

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

def defect (Y M d A H h : PTm n) :=
  positive (qsub (naturalPoint d) (energy (deviation (gram Y M d) d (A*H) (h+h)) d d))

def missing (Q Y v M d w : PTm n) :=
  positive (qsub (naturalPoint (d*w)) (energy (lost Q Y v M d) M d))

def losses (S : PTm 3) (Q G v M d y A H h w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    let Y := translate S (Syn.shift M) (Syn.shift d) (var 0) (Syn.shift y)
    defect Y (Syn.shift M) (Syn.shift d) (Syn.shift A) (Syn.shift H) (Syn.shift h) ⋏
      missing (Syn.shift Q) Y (Syn.shift v) (Syn.shift M) (Syn.shift d) (Syn.shift w))

def near (T : PTm 3) (G v d x A H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    isometry (gram (translate T (Syn.shift v) (Syn.shift d) (var 0) (Syn.shift x))
      (Syn.shift v) (Syn.shift d)) (Syn.shift d) (Syn.shift A) (Syn.shift H))

ipra_subst defect
ipra_subst missing
ipra_subst losses [Syn.subst_shift,Syn.shift_subst]
ipra_subst near [Syn.subst_shift,Syn.shift_subst]

theorem one_block (Q X Y v M d A H h w : PTm n)
    (hc : Γ ⊢[PRAAx] coisometry Q v M)
    (pr : Γ ⊢[PRAAx] same X (rightMap Q Y v M d) v d)
    (split : Γ ⊢[PRAAx] H ≐ h+h+w) (hh : Γ ⊢[PRAAx] le one h)
    (a : Γ ⊢[PRAAx] defect Y M d A H h) (b : Γ ⊢[PRAAx] missing Q Y v M d w) :
    Γ ⊢[PRAAx] isometry (gram X v d) d A H := by
  have f := error_of_energy Y M d (A*H) h (le_trans hh (le_add_right _ _)) a
  exact SpreadGramError.near _ _ _ _ _ _ _ _ _ _
    (.andI split (.andI f (.andI (pythagoras _ _ _ _ _ _ hc pr) b)))

theorem all_near (T S : PTm 3) (Q G v M d x y A H h w : PTm n)
    (hc : Γ ⊢[PRAAx] coisometry Q v M)
    (pr : Γ ⊢[PRAAx] image T S Q G v M d x y)
    (split : Γ ⊢[PRAAx] H ≐ h+h+w) (hh : Γ ⊢[PRAAx] le one h)
    (e : Γ ⊢[PRAAx] losses S Q G v M d y A H h w) :
    Γ ⊢[PRAAx] near T G v d x A H := by
  unfold near
  ipra_enter [hg] with [hc,split,hh] using [subst_coisometry,subst_isometry,subst_gram,subst_translate]
  have p := pr.allOpen.wk.impE hg
  have a := e.allOpen.wk.impE hg
  exact one_block _ _ _ _ _ _ _ _ _ _ hc p split hh a.andE₁ a.andE₂

#print axioms one_block
#print axioms all_near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectedOrbit
