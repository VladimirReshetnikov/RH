import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousBuffer

/-! Evaluate the degree-d part of the rational polynomial W times A^h
on an arbitrary vector. Terms of other degrees contribute zero. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qmul_zero_left)
open GaussianRationalMonicReconstruction (spike subst_spike spike_hit spike_miss)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianRationalPowerAlgebra (qmul_commutative)
open MonomialValue (monomial subst_monomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedOrder (W A B h d U i : PTm n) :=
  spike d (embed (orderCoefficient W A B i h)) (digitTotal (succ d) U i)
ipra_subst selectedOrder [subst_spike,subst_embed,subst_orderCoefficient,subst_digitTotal]

def selectedData (W A B h d U : PTm n) :=
  pairT (pairT W A) (pairT (pairT B h) (pairT d U))
ipra_subst selectedData

def selectedBody : PTm 2 :=
  let x := fstT (var 1)
  let y := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  selectedOrder (fstT x) (sndT x) (fstT y) (sndT y) (fstT z) (sndT z) (var 0)

theorem selected_body_at (W A B h d U i : PTm n) :
    Γ ⊢[PRAAx] inst2 selectedBody i (selectedData W A B h d U) ≐ selectedOrder W A B h d U i := by
  ipra_eval [selectedBody,selectedData,subst_selectedOrder]

def orderPartBody : PTm 2 :=
  let v := sndT (var 1)
  let u := sndT (sndT v)
  let x := fstT v
  let y := fstT (sndT v)
  qmul (selectedOrder (fstT x) (sndT x) (fstT y) (sndT y) (fstT u) (sndT u) (var 0))
    (monomial (fstT (var 1)) (succ (fstT u)) (sndT u) (var 0))

def orderPart (W A B h d U J w : PTm n) :=
  GaussianRationalFiniteSum.sum orderPartBody J (pairT w (selectedData W A B h d U))
ipra_subst orderPart [GaussianRationalFiniteSum.subst_sum,subst_selectedData]

theorem order_part_at (W A B h d U w i : PTm n) :
    Γ ⊢[PRAAx] inst2 orderPartBody i (pairT w (selectedData W A B h d U)) ≐
      qmul (selectedOrder W A B h d U i) (monomial w (succ d) U i) := by
  ipra_eval [orderPartBody,selectedData,subst_selectedOrder,GaussianRationalHorner.subst_qmul,subst_monomial]

#print axioms selected_body_at
#print axioms order_part_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
