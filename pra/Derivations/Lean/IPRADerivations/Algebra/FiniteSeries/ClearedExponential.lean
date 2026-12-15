import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeight
import IPRADerivations.Algebra.FiniteSeries.OrderPower

/-! # Cleared exponential summands on finite series

The term of order i carries the scalar weight at clearing degree d
and the coefficient factor X^((p+1)i). A series of order a gives
a summand of order at least ai. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Analysis.ExponentialScalar (weight subst_weight)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mainData (p k F R S X d A : PTm n) :=
  pairT (pairT (pairT p k) (pairT F R)) (pairT (pairT S X) (pairT d A))
ipra_subst mainData

variable [Coefficients]

def jetPiece (p k F R S X d N m A : PTm n) :=
  let q := pw p k
  jetScale q F N (weight p k d m)
    (jetAct q F R S N (coeffPower q F R S X ((p+one)*m)) A)
omit [Coefficients] in
ipra_subst jetPiece [subst_jetScale,subst_jetAct,subst_weight,subst_coeffPower]

theorem jet_piece_congr (p k F R S X d N : PTm n) {m m' A A' : PTm n}
    (hm : Γ ⊢[PRAAx] m ≐ m') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] jetPiece p k F R S X d N m A ≐ jetPiece p k F R S X d N m' A' := by
  ipra_rw [hm,hA] using [subst_jetPiece]

def jetMainTerm (p k F R S X d N A i : PTm n) :=
  jetPiece p k F R S X d N i (jetPower (pw p k) F R S N A i)
omit [Coefficients] in
ipra_subst jetMainTerm [subst_jetPiece,subst_jetPower]

omit [Coefficients] in
def jetMainData (p k F R S X d N A : PTm n) :=
  pairT N (mainData p k F R S X d A)
omit [Coefficients] in
ipra_subst jetMainData [subst_mainData]

def jetMainBody : PTm 2 :=
  let v := sndT (var 1)
  let a := fstT (fstT v)
  let b := sndT (fstT v)
  let c := fstT (sndT v)
  let e := sndT (sndT v)
  jetMainTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (fstT (var 1)) (sndT e) (var 0)

theorem jet_main_at (p k F R S X d N A i : PTm n) :
    Γ ⊢[PRAAx] inst2 jetMainBody i (jetMainData p k F R S X d N A) ≐
      jetMainTerm p k F R S X d N A i := by
  ipra_eval [jetMainBody,jetMainData,mainData,subst_jetMainTerm]

theorem jet_main_below (p k F R S X d N A a m i : PTm n)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F N A a)
    (hi : Γ ⊢[PRAAx] lt i N) (low : Γ ⊢[PRAAx] lt i (a*m)) :
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X d N A m) i ≐ coeffZero (pw p k) F := by
  refine jet_vanish_at _ _ _ _ _ _ ?_ hi low
  exact jet_vanish_scale _ _ _ _ _ _ (jet_vanish_act _ _ _ _ _ _ _ _ (jet_vanish_power _ _ _ _ _ _ _ _ hA))

#print axioms subst_mainData
#print axioms subst_jetPiece
#print axioms jet_piece_congr
#print axioms subst_jetMainTerm
#print axioms subst_jetMainData
#print axioms jet_main_at
#print axioms jet_main_below

end LeanProofs.IPRA.Algebra.FiniteSeries
