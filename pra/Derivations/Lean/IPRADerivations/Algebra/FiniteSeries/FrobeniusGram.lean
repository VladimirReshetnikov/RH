import IPRADerivations.Algebra.FiniteSeries.FormPairing
import IPRADerivations.Algebra.FiniteSeries.CoefficientActionSum

/-! # The weighted Gram matrix with a Frobenius power on the first coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_act_scaled_coeff (p F R S N a C Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetAct p F R S N (coeffScale p F a C) Z ≐
      jetScale p F N a (jetAct p F R S N C Z) := by
  apply sequence_congr_bounded jetActBody jetScaleBody
  ipra_enter [hi] with [hp] using [subst_jetActData,subst_jetScaleData,subst_coeffScale,subst_jetAct]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_scale_body _ _ _ _ _).eqSymm)
  exact (coeff_scalar_left _ _ _ _ _ _ _ hp).eqTrans
    (scalar_right_congr _ _ _ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)

def gramData (p F R S M W e u v : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT M W) (pairT e (pairT u v)))
omit [Coefficients] in
ipra_subst gramData

def gramTerm (p F R S M W e u v h : PTm n) :=
  coeffScale p F (entry W h) (coeffMul p F R S
    (coeffPower p F R S (entry (entry M h) u) (pw p e)) (entry (entry M h) v))
omit [Coefficients] in
ipra_subst gramTerm [subst_coeffScale,subst_coeffMul,subst_coeffPower,subst_entry,pw]

def gramBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  gramTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT d) (fstT (sndT d)) (sndT (sndT d)) (var 0)

theorem gram_term_at (p F R S M W e u v h : PTm n) :
    Γ ⊢[PRAAx] inst2 gramBody h (gramData p F R S M W e u v) ≐
      gramTerm p F R S M W e u v h := by
  ipra_eval [gramBody,gramData,subst_gramTerm]

/-- Sum Wₕ Mₕᵤ^(p^e) Mₕᵥ over h. The entries do not involve any series. -/
def frobeniusGram (p F R S M W e m u v : PTm n) :=
  coeffSum gramBody p F m (gramData p F R S M W e u v)
omit [Coefficients] in
ipra_subst frobeniusGram [subst_coeffSum,subst_gramData]

/-- Row u is the coordinate functional at j. -/
def gramRow (p F R S t M W e m u j : PTm n) :=
  (frobeniusGram p F R S M W e m u j ≐ coeffUnit p F R S) ⋏
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
    frobeniusGram (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (Syn.shift M) (Syn.shift W) (Syn.shift e) (Syn.shift m) (Syn.shift u) (var 0) ≐
        coeffZero (Syn.shift p) (Syn.shift F))
omit [Coefficients] in
ipra_subst gramRow [subst_frobeniusGram,subst_coeffUnit,subst_coeffZero,Syn.subst_shift,Syn.shift_subst,neg]

#print axioms jet_act_scaled_coeff
#print axioms gram_term_at

end LeanProofs.IPRA.Algebra.FiniteSeries
