import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameWeightedIncidence

/-! # Testing the incidence sum one form at a time

It suffices to give the sum of F on UZ = 1 for each U with Ueᵢ = 1.
The values supplied for the other rows are irrelevant. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations
open NaturalGram (terms_at dot_symm sum_columns column_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F R : PTm 2} {p t i U x y a : PTm n}

def formBit := FiniteLargestFiber.classBody frameValue
def formData (p t i : PTm n) := pairT (unit p one) (dims p one t one (basisColumn p t i one))
ipra_subst formData [subst_unit,subst_dims,subst_basisColumn]

theorem formBit_at (p t i U : PTm n) :
    Γ ⊢[PRAAx] inst2 formBit U (formData p t i) ≐
      eqb (mul p one t one U (basisColumn p t i one)) (unit p one) :=
  frameFiberBit_at _ _ _ _ _ _ _

theorem incidence_column (F : PTm 2) (p t i U x : PTm n) :
    Γ ⊢[PRAAx] NaturalGram.dot F (colB incidencePair) (pw p t) x (pairT U (lineIncidenceArgs p t i)) ≐
      inst2 formBit U (formData p t i) * NaturalGram.dot rowIncidence F (pw p t) (rowIncidenceData p t U) x := by
  unfold NaturalGram.dot
  apply sum_scale_bounded
  ipra_enter [_hz] using [subst_inst2,subst_formData,subst_lineIncidenceArgs,subst_rowIncidenceData]
  refine (terms_at _ _ _ _ _).eqTrans ((IPRA.mul_comm _ _).eqTrans ?_)
  refine Prf.eqTrans (congrMul ?_ (.eqRefl _)) ((IPRA.mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl _) (terms_at _ _ _ _ _).eqSymm))
  exact ipra_chain [Fubini.col_pt _ _ _ _, incidencePair_at _ _ _, lineIncidenceTerm_at _ _ _ _ _,
    congrMul (formBit_at _ _ _ _).eqSymm (rowIncidence_at _ _ _ _).eqSymm]

def formSums (F R : PTm 2) (p t i x y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift t)) ⟶
    mul (Syn.shift p) one (Syn.shift t) one (var 0)
      (basisColumn (Syn.shift p) (Syn.shift t) (Syn.shift i) one) ≐ unit (Syn.shift p) one ⟶
    inst2 R (var 0) (Syn.shift y) ≐ NaturalGram.dot rowIncidence F (pw (Syn.shift p) (Syn.shift t))
      (rowIncidenceData (Syn.shift p) (Syn.shift t) (var 0)) (Syn.shift x))

ipra_subst formSums [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_mul,subst_basisColumn,
  subst_unit,NaturalGram.subst_dot,subst_rowIncidenceData]

theorem formSums_at (h : Γ ⊢[PRAAx] formSums F R p t i x y)
    (hU : Γ ⊢[PRAAx] lt U (pw p t))
    (ok : Γ ⊢[PRAAx] mul p one t one U (basisColumn p t i one) ≐ unit p one) :
    Γ ⊢[PRAAx] inst2 R U y ≐ NaturalGram.dot rowIncidence F (pw p t) (rowIncidenceData p t U) x := by
  ipra_elim h at U with [hU,ok] using [formSums,subst_inst2,subst_mul,subst_basisColumn,subst_unit,
    NaturalGram.subst_dot,subst_rowIncidenceData]

theorem form_sums_incidence (h : Γ ⊢[PRAAx] formSums F R p t i x y) :
    Γ ⊢[PRAAx] NaturalGram.dot formBit R (pw p t) (formData p t i) y ≐
      NaturalGram.dot (oB incidencePair) F (pw p t) (incidenceData p t i) x := by
  refine Prf.eqTrans ?_ (dot_symm _ _ _ _ _)
  refine Prf.eqTrans ?_ (sum_columns _ _ _ _ _ _).eqSymm
  unfold NaturalGram.dot
  apply sum_congr_bounded
  ipra_enter [hU] with [h] using [subst_formData,subst_formSums,subst_lineIncidenceArgs]
  refine (terms_at _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ ((column_dot _ _ _ _ _ _).eqTrans (incidence_column _ _ _ _ _ _)).eqSymm)
  ipra_scope k sh Δ
  ipra_cases eq_or_ne (mul (sh p) one (sh t) one k (basisColumn (sh p) (sh t) (sh i) one))
    (unit (sh p) one) as [ok,bad] with [h,hU]
  · exact congrMul (.eqRefl _) (formSums_at h hU ok)
  · have no := (formBit_at _ _ _ _).eqTrans (eqb_of_ne bad)
    exact (mul_eq_zero_of_left no).eqTrans (mul_eq_zero_of_left no).eqSymm

theorem weighted_form_sums (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (h0 : Γ ⊢[PRAAx] inst2 F zero x ≐ zero)
    (h : Γ ⊢[PRAAx] lineValue F p t i x a) (r : Γ ⊢[PRAAx] formSums F R p t i x y) :
    Γ ⊢[PRAAx] NaturalGram.dot formBit R (pw p t) (formData p t i) y ≐
      pw p (monus t two) * (a + ap2 (sumF F) (pw p t) x) :=
  (form_sums_incidence r).eqTrans (weighted_line_incidence hp ht hi h0 h)

#print axioms formBit_at
#print axioms incidence_column
#print axioms formSums_at
#print axioms form_sums_incidence
#print axioms weighted_form_sums

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
