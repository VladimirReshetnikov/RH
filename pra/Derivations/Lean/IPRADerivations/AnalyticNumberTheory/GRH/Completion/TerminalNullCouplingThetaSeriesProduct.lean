import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPrefix

/-! Store the Cauchy product as a coefficient program. Its coefficient
of degree m depends only on the two input series through degree m. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def productData (q F R S x y : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT x y)
ipra_subst productData

def productBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  cauchy f g (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

theorem product_at (f g : PTm 2) (q F R S x y m : PTm n) :
    Γ ⊢[PRAAx] inst2 (productBody f g) m (productData q F R S x y) ≐ cauchy f g q F R S x y m := by
  ipra_eval [productBody,productData,subst_cauchy]

private def sameThrough (f g : PTm 2) (x y m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))
ipra_subst sameThrough [subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem same_through_at {f g : PTm 2} {x y m : PTm n} (i : PTm n)
    (h : Γ ⊢[PRAAx] sameThrough f g x y m) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g i y := by
  ipra_elim h at i with [hi] using [sameThrough,subst_inst2]

theorem cauchy_congr (f g f' g' : PTm 2) (q F R S x y x' y' m : PTm n)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 f' (var 0) (Syn.shift x')))
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ inst2 g' (var 0) (Syn.shift y'))) :
    Γ ⊢[PRAAx] cauchy f g q F R S x y m ≐ cauchy f' g' q F R S x' y' m := by
  apply fold_congr (crossBody f g) (crossBody f' g')
  change Γ ⊢[PRAAx] sameThrough g g' y y' m at hg
  ipra_enter [hi] with [hg] using [subst_crossData,subst_sameThrough]
  ipra_scope i sh Δ shifting [m]
  refine (cross_at f g _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (cross_at f' g' _ _ _ _ _ _ _ _).eqSymm)
  refine product_congr _ _ _ (hf.allOpen.wk.impE hi) ?_
  have hj : Δ ⊢[PRAAx] lt (monus m' i) (succ m') :=
    (succ_monus_succ _ _).eqTrans (Common.monus_le_self _ _)
  exact same_through_at _ hg hj

#print axioms subst_productData
#print axioms product_at
#print axioms subst_sameThrough
#print axioms cauchy_congr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
