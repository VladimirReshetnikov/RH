import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldScalar

/-! The coefficient of degree m in a Cauchy product is the sum of
the packed products at complementary indices i and m − i. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossData (q F R S x y m : PTm n) :=
  pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) m)
ipra_subst crossData

def crossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let m := sndT (sndT (var 1))
  monicMul (fstT a) (sndT a) (fstT b) (sndT b)
    (inst2 f (var 0) (fstT c)) (inst2 g (monus m (var 0)) (sndT c))

theorem cross_at (f g : PTm 2) (q F R S x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossBody f g) i (crossData q F R S x y m) ≐
      monicMul q F R S (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval [crossBody,crossData,subst_monicMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) m)
  exact product_congr _ _ _ (congrInst2 f (.eqRefl i) data.fstE.fstE)
    (congrInst2 g (congrMonus data.sndE (.eqRefl i)) data.fstE.sndE)

def cauchy (f g : PTm 2) (q F R S x y m : PTm n) :=
  residueVectorSumFold (crossBody f g) q F (succ m) (crossData q F R S x y m)
ipra_subst cauchy [subst_residueVectorSumFold,subst_crossData]

#print axioms subst_crossData
#print axioms cross_at
#print axioms subst_cauchy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
