import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTaggedIteration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue

/-! # Detecting returns of a tagged action by cyclic labels

If a step advances a label by one modulo d, a return must take a
multiple of d steps. Neither injectivity of the tags nor distinctness
of the labels is needed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (rem_succ_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (not_dvd_of_lt)
open LeanProofs.IPRA.Foundations.ChineseRemainder (dvd_of_rem_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range subst_range)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C a N d i j z : PTm n}

def cyclicLabels (C a N d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let c := entry (Syn.shift C) (var 0)
    lt c (Syn.shift d) ⋏
      entry (Syn.shift C) (entry (Syn.shift a) (var 0)) ≐ rem (succ c) (Syn.shift d))

ipra_subst cyclicLabels [Syn.shift_subst,Syn.subst_shift,subst_entry,rem]

theorem cyclicLabels_at (hc : Γ ⊢[PRAAx] cyclicLabels C a N d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (entry C j) d ⋏ entry C (entry a j) ≐ rem (succ (entry C j)) d := by
  ipra_elim hc at j with [hj] using [cyclicLabels,subst_entry,rem]

theorem destination_label (i : PTm n) (ha : Γ ⊢[PRAAx] range a N)
    (hc : Γ ⊢[PRAAx] cyclicLabels C a N d) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry C (destination a j i) ≐ rem (entry C j + i) d := by
  ipra_induct i using [subst_entry,subst_destination,rem]
  · ipra_rw [destination_zero,add_zero] using [subst_entry,rem]
    have h := (cyclicLabels_at hc hj).andE₁
    exact (Division.div_mod_of_lt (pos_of_lt h) h).andE₂.eqSymm
  · ipra_step [ih] with [ha,hc,hj] using [subst_range,subst_cyclicLabels,subst_entry,subst_destination,rem]
    ipra_scope k sh Δ
    have step := cyclicLabels_at hc (destination_lt_of_range k ha hj)
    ipra_rw [destination_succ,step.andE₂,add_succ] using [subst_entry,rem]
    have hd := pos_of_lt step.andE₁
    exact rem_succ_congr hd ((Division.div_mod_of_lt hd step.andE₁).andE₂.eqTrans ih)

theorem return_divides (ha : Γ ⊢[PRAAx] range a N) (hc : Γ ⊢[PRAAx] cyclicLabels C a N d)
    (hj : Γ ⊢[PRAAx] lt j N) (eq : Γ ⊢[PRAAx] j ≐ destination a j i) :
    Γ ⊢[PRAAx] rem i d ≐ zero := by
  have bound := (cyclicLabels_at hc hj).andE₁
  have hd := pos_of_lt bound
  have same := (Division.div_mod_of_lt hd bound).andE₂.eqTrans
    ((entry_congr (.eqRefl C) eq).eqTrans (destination_label i ha hc hj))
  ipra_rw [hd] at same using [rem]
  exact (congrAp2 remF (.eqRefl i) hd).eqTrans (dvd_of_rem_eq same)

theorem noReturns_of_labels_lt (ha : Γ ⊢[PRAAx] range a N) (hc : Γ ⊢[PRAAx] cyclicLabels C a N d)
    (hpos : Γ ⊢[PRAAx] lt zero i) (hlt : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] noReturns a N i := by
  unfold noReturns neg
  ipra_enter [hj,eq] with [ha,hc,hpos,hlt] using [subst_range,subst_cyclicLabels,subst_destination]
  exact (not_dvd_of_lt hpos hlt).impE (return_divides ha hc hj eq)

theorem noReturns_of_labels (ha : Γ ⊢[PRAAx] range a N) (hc : Γ ⊢[PRAAx] cyclicLabels C a N d)
    (hd : Γ ⊢[PRAAx] d ≐ succ z) (hi : Γ ⊢[PRAAx] lt i z) :
    Γ ⊢[PRAAx] noReturns a N (succ i) :=
  noReturns_of_labels_lt ha hc (zero_lt_succ i)
    (lt_congr (.eqRefl _) hd.eqSymm (Order.lt_succ_of_le hi))

#print axioms destination_label
#print axioms noReturns_of_labels

end LeanProofs.IPRA.Analysis.RationalBlockProjection
