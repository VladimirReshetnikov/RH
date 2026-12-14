import IPRADerivations.Algebra.FiniteSeries.Coefficients
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! Copy each row into disjoint coordinate classes. Row w*h+c
uses precisely the columns congruent to c modulo w, reading from
the corresponding columns of row h. Each copy retains its weight. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem copy_index (m w h c : PTm n) (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w) :
    Γ ⊢[PRAAx] lt (w*h+c) (w*m) ⋏ quo (w*h+c) w ≐ h ⋏ rem (w*h+c) w ≐ c := by
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ c) hc)
  have dec := div_mod_unique_at (q := h) pos (.eqRefl _) hc
  exact .andI (Division.lt_mul_of_quo_lt pos (lt_congr dec.andE₁.eqSymm (.eqRefl _) hh)) dec

def copyWeightBody : PTm 2 :=
  entry (sndT (var 1)) (quo (var 0) (fstT (var 1)))

def copyWeights (m w W : PTm n) := sequence copyWeightBody (w*m) (pairT w W)
ipra_subst copyWeights [subst_sequence]

theorem copy_weights_at (m w W h c : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w) :
    Γ ⊢[PRAAx] entry (copyWeights m w W) (w*h+c) ≐ entry W h := by
  have dec := copy_index m w h c hh hc
  refine (sequence_decode copyWeightBody dec.andE₁).eqTrans
    (Prf.eqTrans ?_ (entry_congr (.eqRefl _) dec.andE₂.andE₁))
  ipra_eval [copyWeightBody,subst_entry,quo]

variable [Coefficients]

def copyCellBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let A := sndT (sndT (var 1))
  select (eqb (rem (var 0) (fstT v)) (sndT v)) (coeffZero (fstT u) (sndT u))
    (entry A (quo (var 0) (fstT v)))

def copyRow (p F t w A c : PTm n) :=
  sequence copyCellBody (t*w) (pairT (pairT p F) (pairT (pairT w c) A))
omit [Coefficients] in
ipra_subst copyRow [subst_sequence]

theorem copy_row_at (p F t w A c u : PTm n) (hu : Γ ⊢[PRAAx] lt u (t*w)) :
    Γ ⊢[PRAAx] entry (copyRow p F t w A c) u ≐
      select (eqb (rem u w) c) (coeffZero p F) (entry A (quo u w)) := by
  refine (sequence_decode copyCellBody hu).eqTrans ?_
  ipra_eval [copyCellBody,subst_entry,subst_select,subst_eqb,subst_coeffZero,rem,quo]

def copyRowBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let M := sndT (sndT (var 1))
  copyRow (fstT u) (sndT u) (fstT v) (sndT v)
    (entry M (quo (var 0) (sndT v))) (rem (var 0) (sndT v))

def copyMatrix (p F t m w M : PTm n) :=
  sequence copyRowBody (w*m) (pairT (pairT p F) (pairT (pairT t w) M))
omit [Coefficients] in
ipra_subst copyMatrix [subst_sequence]

theorem copy_matrix_row (p F t m w M h c : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w) :
    Γ ⊢[PRAAx] entry (copyMatrix p F t m w M) (w*h+c) ≐ copyRow p F t w (entry M h) c := by
  have dec := copy_index m w h c hh hc
  refine (sequence_decode copyRowBody dec.andE₁).eqTrans ?_
  refine Prf.eqTrans (t := copyRow p F t w (entry M (quo (w*h+c) w)) (rem (w*h+c) w)) ?_ ?_
  · ipra_eval [copyRowBody,subst_copyRow,subst_entry,quo,rem]
  · ipra_rw [dec.andE₂.andE₁,dec.andE₂.andE₂] using [subst_copyRow,subst_entry]

theorem copy_matrix_same (p F t m w M h c u : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w)
    (hu : Γ ⊢[PRAAx] lt u (t*w)) (he : Γ ⊢[PRAAx] rem u w ≐ c) :
    Γ ⊢[PRAAx] entry (entry (copyMatrix p F t m w M) (w*h+c)) u ≐ entry (entry M h) (quo u w) :=
  (entry_congr (copy_matrix_row _ _ _ _ _ _ _ _ hh hc) (.eqRefl _)).eqTrans
    ((copy_row_at _ _ _ _ _ _ _ hu).eqTrans (select_one _ _ _ (eqb_of_eq he)))

theorem copy_matrix_other (p F t m w M h c u : PTm n)
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w)
    (hu : Γ ⊢[PRAAx] lt u (t*w)) (hne : Γ ⊢[PRAAx] neg (rem u w ≐ c)) :
    Γ ⊢[PRAAx] entry (entry (copyMatrix p F t m w M) (w*h+c)) u ≐ coeffZero p F :=
  (entry_congr (copy_matrix_row _ _ _ _ _ _ _ _ hh hc) (.eqRefl _)).eqTrans
    ((copy_row_at _ _ _ _ _ _ _ hu).eqTrans (select_zero _ _ _ (eqb_of_ne hne)))

#print axioms copy_index
#print axioms subst_copyWeights
#print axioms copy_weights_at
#print axioms subst_copyRow
#print axioms copy_row_at
#print axioms subst_copyMatrix
#print axioms copy_matrix_row
#print axioms copy_matrix_same
#print axioms copy_matrix_other

end LeanProofs.IPRA.Algebra.FiniteSeries
