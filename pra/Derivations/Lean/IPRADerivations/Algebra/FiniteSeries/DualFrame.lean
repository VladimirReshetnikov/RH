import IPRADerivations.Algebra.FiniteSeries.FrobeniusGram

/-! # A weighted resolution of the identity by two coefficient matrices -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def crossGramData (p F R S M Y W j v : PTm n) :=
  pairT (pairT (pairT p F) (pairT R S)) (pairT (pairT M Y) (pairT W (pairT j v)))
omit [Coefficients] in
ipra_subst crossGramData

def crossTerm (p F R S M Y W j v h : PTm n) :=
  coeffScale p F (entry W h) (coeffMul p F R S
    (entry (entry Y h) j) (entry (entry M h) v))
omit [Coefficients] in
ipra_subst crossTerm [subst_coeffScale,subst_coeffMul,subst_entry]

def crossGramBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  crossTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT d) (fstT (sndT d)) (sndT (sndT d)) (var 0)

theorem cross_term_at (p F R S M Y W j v h : PTm n) :
    Γ ⊢[PRAAx] inst2 crossGramBody h (crossGramData p F R S M Y W j v) ≐
      crossTerm p F R S M Y W j v h := by
  ipra_eval [crossGramBody,crossGramData,subst_crossTerm]

/-- Entry (j,v) of the product of the transpose of Y, the diagonal
matrix of multiplicities W, and M. -/
def crossGram (p F R S M Y W m j v : PTm n) :=
  coeffSum crossGramBody p F m (crossGramData p F R S M Y W j v)
omit [Coefficients] in
ipra_subst crossGram [subst_coeffSum,subst_crossGramData]

def dualRow (p F R S t M Y W m j : PTm n) :=
  (crossGram p F R S M Y W m j j ≐ coeffUnit p F R S) ⋏
  Fm.all (lt (var 0) (Syn.shift t) ⟶ neg (Syn.shift j ≐ var 0) ⟶
    crossGram (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift M)
      (Syn.shift Y) (Syn.shift W) (Syn.shift m) (Syn.shift j) (var 0) ≐ coeffZero (Syn.shift p) (Syn.shift F))
omit [Coefficients] in
ipra_subst dualRow [subst_crossGram,subst_coeffUnit,subst_coeffZero,neg,Syn.subst_shift,Syn.shift_subst]

/-- This condition can be checked once, independently of any Frobenius or permutation. -/
def dualFrame (p F R S t M Y W m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    dualRow (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift t)
      (Syn.shift M) (Syn.shift Y) (Syn.shift W) (Syn.shift m) (var 0))
omit [Coefficients] in
ipra_subst dualFrame [subst_dualRow,Syn.subst_shift,Syn.shift_subst]

theorem dual_frame_at (p F R S t M Y W m j : PTm n)
    (frame : Γ ⊢[PRAAx] dualFrame p F R S t M Y W m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] dualRow p F R S t M Y W m j := by
  unfold dualFrame at frame
  ipra_elim frame at j with [hj] using [subst_dualRow]

#print axioms cross_term_at
#print axioms dual_frame_at

end LeanProofs.IPRA.Algebra.FiniteSeries
