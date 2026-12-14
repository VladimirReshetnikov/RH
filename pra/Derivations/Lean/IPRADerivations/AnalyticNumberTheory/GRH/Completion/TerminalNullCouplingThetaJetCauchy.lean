import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetAssoc

/-! A Cauchy product whose coefficients are themselves finite series.
The outer degree m selects a sum over complementary indices. Each
inner degree below N reads a sum of ordinary Cauchy coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetCrossData (q F R S N x y m : PTm n) := tripleData q F R S x y N m
ipra_subst jetCrossData [subst_tripleData]

def jetCrossBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT d)
    (inst2 f (var 0) (fstT c)) (inst2 g (monus (sndT d) (var 0)) (sndT c))

theorem jet_cross_at (f g : PTm 2) (q F R S N x y m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetCrossBody f g) i (jetCrossData q F R S N x y m) ≐
      jetMul q F R S N (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval [jetCrossBody,jetCrossData,tripleData,subst_jetMul,subst_inst2]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT x y) (pairT N m))
  exact jet_mul_congr _ _ _ _ _ (congrInst2 f (.eqRefl i) data.fstE.fstE)
    (congrInst2 g (congrMonus data.sndE.sndE (.eqRefl i)) data.fstE.sndE)

def jetCauchy (f g : PTm 2) (q F R S N x y m : PTm n) :=
  jetSum (jetCrossBody f g) q F N (succ m) (jetCrossData q F R S N x y m)
ipra_subst jetCauchy [subst_jetSum,subst_jetCrossData]

theorem jet_cauchy_at (f g : PTm 2) (q F R S N x y m l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] entry (jetCauchy f g q F R S N x y m) l ≐
      residueVectorSumFold (jetSlice (jetCrossBody f g)) q F (succ m)
        (pairT l (jetCrossData q F R S N x y m)) :=
  jet_sum_at _ _ _ _ _ _ _ hl

theorem jet_cross_slice_at (f g : PTm 2) (q F R S N x y m i l : PTm n)
    (hl : Γ ⊢[PRAAx] lt l N) :
    Γ ⊢[PRAAx] inst2 (jetSlice (jetCrossBody f g)) i (pairT l (jetCrossData q F R S N x y m)) ≐
      cauchy jetEntry jetEntry q F R S (inst2 f i x) (inst2 g (monus m i) y) l :=
  (jet_slice_at _ _ _ _).eqTrans
    ((entry_congr (jet_cross_at _ _ _ _ _ _ _ _ _ _ _) (.eqRefl l)).eqTrans
      (jet_mul_at _ _ _ _ _ _ _ _ hl))

#print axioms subst_jetCrossData
#print axioms jet_cross_at
#print axioms subst_jetCauchy
#print axioms jet_cauchy_at
#print axioms jet_cross_slice_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
