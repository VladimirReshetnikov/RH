import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAutomorphismList
import IPRADerivations.Foundations.GuardedTotalization

/-! Extend a complement automorphism by the identity on the final
coordinates. Agreement on the larger square implies agreement on
the original square, including the case of an empty complement. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianTranslatedNonconstant (subst_recode recode_congr)
open SpreadNeighborCancellation (equal subst_equal at_entry)
open SpreadNeighborUniqueness (uniqueAt subst_uniqueAt identify)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extend (X M i j : PTm n) :=
  let a := eqb (monus (succ i) M) zero
  let b := eqb (monus (succ j) M) zero
  sel (a*b) (cell X i j) (delta i j)

def body : PTm 2 :=
  let z := sndT (var 1)
  extend (sndT z) (fstT z) (fstT (var 1)) (var 0)

def rows : PTm 2 :=
  sequence body (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def pad (X M N : PTm n) :=
  sequence rows N (pairT N (pairT M X))

ipra_subst extend [sel,subst_cell,subst_delta]
ipra_subst pad [subst_sequence]

variable {M N i j X Y : PTm n}

theorem read (X M : PTm n) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (pad X M N) i j ≐ extend X M i j := by
  have a : Γ ⊢[PRAAx] inst2 rows i (pairT N (pairT M X)) ≐
      sequence body N (pairT i (pairT M X)) := by ipra_eval [rows,subst_sequence]
  refine (entry_congr ((sequence_decode rows hi).eqTrans a) (.eqRefl _)).eqTrans
    ((sequence_decode body hj).eqTrans ?_)
  ipra_eval [body,subst_extend]

theorem inside (X : PTm n) (h : Γ ⊢[PRAAx] le M N) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] cell (pad X M N) i j ≐ cell X i j := by
  refine (read X M (le_trans hi h) (le_trans hj h)).eqTrans ?_
  exact sel_one ((congrMul (eqb_of_eq hi) (eqb_of_eq hj)).eqTrans (one_mul _))

theorem recover (h : Γ ⊢[PRAAx] le M N)
    (e : Γ ⊢[PRAAx] equal (pad X M N) (pad Y M N) N N) :
    Γ ⊢[PRAAx] equal X Y M M := by
  ipra_enter [hi,hj] with [h,e] using [subst_equal,subst_pad,subst_recode,subst_cell]
  exact (recode_congr (inside _ h hi hj)).eqSymm.eqTrans
    ((at_entry e (le_trans hi h) (le_trans hj h)).eqTrans (recode_congr (inside _ h hi hj)))

#print axioms read
#print axioms recover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPadding
