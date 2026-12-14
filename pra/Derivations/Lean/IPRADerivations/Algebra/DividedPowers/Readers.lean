import IPRADerivations.Algebra.FiniteSeries.BinomialLinear
import IPRADerivations.Algebra.FiniteSeries.BinomialLeibniz

/-! # Differentiation and linear operations on raw derivative tables

A reader is a term in two variables, the row number and the
code of a table. Differentiating the table shifts the reader by one. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def derivative (f : PTm 2) : PTm 2 := inst2 f (succ (var 0)) (var 1)

omit [Coefficients] in
theorem derivative_at (f : PTm 2) (x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (derivative f) i x ≐ inst2 f (succ i) x := by
  ipra_eval [derivative,subst_inst2]

def scaleReader (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffScale (fstT a) (sndT a) (fstT b) (inst2 f (var 0) (sndT b))

def multiplyReader (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  coeffMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (inst2 f (var 0) (sndT c))

def addReader (f g : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  coeffAdd (fstT a) (sndT a) (inst2 f (var 0) (fstT b)) (inst2 g (var 0) (sndT b))

def linearData (q F a x : PTm n) := pairT (pairT q F) (pairT a x)
omit [Coefficients] in
ipra_subst linearData

theorem scale_reader_at (f : PTm 2) (q F a x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaleReader f) i (linearData q F a x) ≐ coeffScale q F a (inst2 f i x) := by
  ipra_eval [scaleReader,linearData,subst_coeffScale,subst_inst2]
  exact scalar_right_congr _ _ _
    (congrInst2 f (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem multiply_reader_at (f : PTm 2) (q F R S a x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (multiplyReader f) i (productData q F R S a x) ≐ coeffMul q F R S a (inst2 f i x) := by
  ipra_eval [multiplyReader,productData,subst_coeffMul,subst_inst2]
  exact mul_pair_congr _ _ _ _ (.eqRefl _)
    (congrInst2 f (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem add_reader_at (f g : PTm 2) (q F x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (addReader f g) i (linearData q F x y) ≐
      coeffAdd q F (inst2 f i x) (inst2 g i y) := by
  ipra_eval [addReader,linearData,subst_coeffAdd,subst_inst2]
  exact sum_congr _ _
    (congrInst2 f (.eqRefl _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
    (congrInst2 g (.eqRefl _) ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

#print axioms derivative_at
#print axioms scale_reader_at
#print axioms multiply_reader_at
#print axioms add_reader_at

end LeanProofs.IPRA.Algebra.DividedPowers
