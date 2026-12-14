import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCauchy

/-! Read one term of the triple Cauchy product. The outer index i
is paired with the fixed coefficient data, leaving j as the inner index. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (product_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tripleData (q F R S x y z m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT z m))
ipra_subst tripleData

def tripleBody (f g h : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let j := var 0
  let t := sndT (var 1)
  let a := fstT (fstT t)
  let b := sndT (fstT t)
  let c := fstT (sndT t)
  let d := sndT (sndT t)
  let mul := monicMul (fstT a) (sndT a) (fstT b) (sndT b)
  mul (inst2 f i (fstT c))
    (mul (inst2 g j (sndT c)) (inst2 h (monus (monus (sndT d) i) j) (fstT d)))

theorem triple_at (f g h : PTm 2) (q F R S x y z m i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (tripleBody f g h) j (pairT i (tripleData q F R S x y z m)) ≐
      monicMul q F R S (inst2 f i x)
        (monicMul q F R S (inst2 g j y) (inst2 h (monus (monus m i) j) z)) := by
  ipra_eval [tripleBody,tripleData,subst_monicMul,subst_inst2]
  let t := pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT z m))
  have hi := fst_pair (Γ := Γ) i t
  have data := (snd_pair (Γ := Γ) i t).sndE
  refine product_congr _ _ _ (congrInst2 f hi data.fstE.fstE) ?_
  refine product_congr _ _ _ (congrInst2 g (.eqRefl j) data.fstE.sndE) ?_
  exact congrInst2 h (congrMonus (congrMonus data.sndE.sndE hi) (.eqRefl j)) data.sndE.fstE

#print axioms subst_tripleData
#print axioms triple_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
