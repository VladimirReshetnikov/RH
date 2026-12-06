import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialBuffers
import IPRADerivations.Core.BinderTactics

/-! # The original Horner derivative on generated polynomial buffers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalDerivativeBuffers

open_ipra
open GaussianRationalHorner (horner qzero qadd qmul subst_horner subst_qzero subst_qadd)
open GaussianRationalHornerDerivative (derivativePrefix prefixF evaluate prefix_zero prefix_succ subst_derivativePrefix)
open GaussianRationalLinearProduct (padded_inside horner_ext)
open GaussianRationalPolynomialBuffers
  (zeros zeros_length zeros_prefix appendZero append_length append_lookup leftPad pad_length pad_leading_prefix pad_tail_prefix
    added added_prefix added_length distribute_right subst_appendZero subst_leftPad subst_added subst_zeros)
open GaussianRationalSumAlgebra (qadd_associative shuffle_four)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qzero_canonical qmul_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

private def agrees (C D N : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift C) (var 0) ≐ entry (Syn.shift D) (var 0))
private def extLaw (C D z N k : PTm n) : Fm PTm n :=
  le k N ⟶ derivativePrefix C z k ≐ derivativePrefix D z k

ipra_subst agrees [Syn.subst_shift, Syn.shift_subst, subst_entry]
ipra_subst extLaw

theorem derivative_prefix_ext (C D z N k : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift C) (var 0) ≐ entry (Syn.shift D) (var 0)))
    (hk : Γ ⊢[PRAAx] le k N) : Γ ⊢[PRAAx] derivativePrefix C z k ≐ derivativePrefix D z k := by
  let sh := fun t : PTm n => Syn.shift t
  have hs : Γ.map Fm.shift ⊢[PRAAx] agrees (sh C) (sh D) (sh N) := by
    change Γ ⊢[PRAAx] agrees C D N at h
    simpa only [Fm.shift, Syn.shift, sh, subst_agrees] using h.shift
  have all : Γ ⊢[PRAAx] .all (extLaw (sh C) (sh D) (sh z) (sh N) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_extLaw]
    · exact .impI ((prefix_zero C z).eqTrans (prefix_zero D z).eqSymm).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (sh N) :: extLaw (sh C) (sh D) (sh z) (sh N) i :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] le i (sh N) := le_trans (le_succ_self _) Prf.hyp0
      have prev := (Prf.hyp1 : Δ ⊢[PRAAx] extLaw (sh C) (sh D) (sh z) (sh N) i).impE hi
      exact (prefix_succ _ _ _).eqTrans ((qadd_congr (qmul_congr prev (.eqRefl _))
        (horner_ext (sh C) (sh D) (sh z) (sh N) i hs.wk.wk hi)).eqTrans (prefix_succ _ _ _).eqSymm)
  have atK : Γ ⊢[PRAAx] extLaw C D z N k := by ipra_simpa_inst [sh, subst_extLaw] using all.allE k
  exact atK.impE hk

/-- Coefficientwise equality suffices for the derivative at the original buffer length. -/
theorem derivative_ext (C D z N : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ N) (hD : Γ ⊢[PRAAx] length D ≐ N)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ entry (Syn.shift C) (var 0) ≐ entry (Syn.shift D) (var 0))) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate D z :=
  (congrAp3 prefixF hC (.eqRefl _) (.eqRefl _)).eqTrans ((derivative_prefix_ext C D z N N h (le_refl _)).eqTrans
    (congrAp3 prefixF hD.eqSymm (.eqRefl _) (.eqRefl _)))

private def zeroValues (C z N : PTm n) : Fm PTm n := .all
  (le (var 0) (Syn.shift N) ⟶ horner (Syn.shift C) (Syn.shift z) (var 0) ≐ qzero)
private def zeroLaw (C z N k : PTm n) : Fm PTm n := le k N ⟶ derivativePrefix C z k ≐ qzero
ipra_subst zeroValues [Syn.subst_shift, Syn.shift_subst]
ipra_subst zeroLaw

private theorem zero_derivative_prefix (C z N : PTm n) (h : Γ ⊢[PRAAx] zeroValues C z N) :
    Γ ⊢[PRAAx] derivativePrefix C z N ≐ qzero := by
  let sh := fun t : PTm n => Syn.shift t
  have hs : Γ.map Fm.shift ⊢[PRAAx] zeroValues (sh C) (sh z) (sh N) := by
    simpa only [Fm.shift, Syn.shift, sh, subst_zeroValues] using h.shift
  have all : Γ ⊢[PRAAx] .all (zeroLaw (sh C) (sh z) (sh N) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_zeroLaw]
    · exact .impI (prefix_zero C z).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (sh N) :: zeroLaw (sh C) (sh z) (sh N) i :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] le i (sh N) := le_trans (le_succ_self _) Prf.hyp0
      have prev := (Prf.hyp1 : Δ ⊢[PRAAx] zeroLaw (sh C) (sh z) (sh N) i).impE hi
      have value : Δ ⊢[PRAAx] le i (sh N) ⟶ horner (sh C) (sh z) i ≐ qzero := by
        have values : Δ ⊢[PRAAx] zeroValues (sh C) (sh z) (sh N) := hs.wk.wk
        simpa only [zeroValues, Fm.subst_imp, Fm.subst_eq, subst_le, subst_horner, subst_qzero, Syn.subst_var,
          Syn.inst_zero, Syn.subst_inst_shift] using values.allE i
      exact (prefix_succ _ _ _).eqTrans ((qadd_congr
        ((qmul_congr prev (.eqRefl _)).eqTrans (qmul_zero_left _)) (value.impE hi)).eqTrans (qzero_add _ qzero_canonical))
  have atN : Γ ⊢[PRAAx] zeroLaw C z N N := by ipra_simpa_inst [sh, subst_zeroLaw] using all.allE N
  exact atN.impE (le_refl _)

theorem zeros_derivative (L z : PTm n) : Γ ⊢[PRAAx] evaluate (zeros L) z ≐ qzero := by
  have h : Γ ⊢[PRAAx] zeroValues (zeros L) z L := by
    unfold zeroValues
    ipra_enter [hi] using [subst_zeros]
    exact zeros_prefix (Syn.shift L) (Syn.shift z) (var 0) hi
  exact (congrAp3 prefixF (zeros_length L) (.eqRefl _) (.eqRefl _)).eqTrans (zero_derivative_prefix _ _ _ h)

theorem append_derivative (C z : PTm n) : Γ ⊢[PRAAx]
    evaluate (appendZero C) z ≐ qadd (qmul (evaluate C z) z) (GaussianRationalHorner.evaluate C z) := by
  let A := appendZero C
  let L := length C
  have matchRows : Γ ⊢[PRAAx] agrees A C L := by
    unfold agrees
    ipra_enter [hi] using [A, L, subst_appendZero, subst_length, subst_entry]
    exact (append_lookup _ _ (le_of_lt hi)).eqTrans (padded_inside _ _ _ hi)
  exact (congrAp3 prefixF (append_length C) (.eqRefl _) (.eqRefl _)).eqTrans
    ((prefix_succ A z L).eqTrans (qadd_congr
      (qmul_congr (derivative_prefix_ext A C z L L matchRows (le_refl _)) (.eqRefl _))
      (horner_ext A C z L L matchRows (le_refl _))))

private def padLaw (C z t k : PTm n) : Fm PTm n := le k (length C) ⟶
  derivativePrefix (leftPad C t) z (t+k) ≐ derivativePrefix C z k
ipra_subst padLaw [subst_length]

theorem pad_derivative (C t z : PTm n) : Γ ⊢[PRAAx] evaluate (leftPad C t) z ≐ evaluate C z := by
  let sh := fun u : PTm n => Syn.shift u
  have h : Γ ⊢[PRAAx] zeroValues (leftPad C t) z t := by
    unfold zeroValues
    ipra_enter [hi] using [subst_leftPad]
    exact pad_leading_prefix (sh C) (sh t) (sh z) (var 0) hi
  have all : Γ ⊢[PRAAx] .all (padLaw (sh C) (sh z) (sh t) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_padLaw]
    · exact .impI ((congrAp3 prefixF (add_zero t) (.eqRefl _) (.eqRefl _)).eqTrans
        ((zero_derivative_prefix _ _ _ h).eqTrans (prefix_zero C z).eqSymm)).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (length (sh C)) :: padLaw (sh C) (sh z) (sh t) i :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] le i (length (sh C)) := le_trans (le_succ_self _) Prf.hyp0
      have prev := (Prf.hyp1 : Δ ⊢[PRAAx] padLaw (sh C) (sh z) (sh t) i).impE hi
      exact (congrAp3 prefixF (by ipra_ring) (.eqRefl _) (.eqRefl _)).eqTrans
        ((prefix_succ _ _ _).eqTrans ((qadd_congr (qmul_congr prev (.eqRefl _))
          (pad_tail_prefix _ _ _ _ hi)).eqTrans (prefix_succ _ _ _).eqSymm))
  have atL : Γ ⊢[PRAAx] padLaw C z t (length C) := by ipra_simpa_inst [sh, subst_padLaw] using all.allE (length C)
  exact (congrAp3 prefixF (pad_length C t) (.eqRefl _) (.eqRefl _)).eqTrans (atL.impE (le_refl _))

private def addLaw (C D z L k : PTm n) : Fm PTm n := le k L ⟶
  derivativePrefix (added C D L) z k ≐ qadd (derivativePrefix C z k) (derivativePrefix D z k)
ipra_subst addLaw

theorem added_derivative (C D L z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ L) (hD : Γ ⊢[PRAAx] length D ≐ L) :
    Γ ⊢[PRAAx] evaluate (added C D L) z ≐ qadd (evaluate C z) (evaluate D z) := by
  let sh := fun u : PTm n => Syn.shift u
  have all : Γ ⊢[PRAAx] .all (addLaw (sh C) (sh D) (sh z) (sh L) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [sh, subst_addLaw]
    · exact .impI ((prefix_zero _ _).eqTrans ((qzero_add _ qzero_canonical).eqSymm.eqTrans
        (qadd_congr (prefix_zero C z).eqSymm (prefix_zero D z).eqSymm))).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) (sh L) :: addLaw (sh C) (sh D) (sh z) (sh L) i :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] le i (sh L) := le_trans (le_succ_self _) Prf.hyp0
      have prev := (Prf.hyp1 : Δ ⊢[PRAAx] addLaw (sh C) (sh D) (sh z) (sh L) i).impE hi
      exact (prefix_succ _ _ _).eqTrans
        ((qadd_congr ((qmul_congr prev (.eqRefl _)).eqTrans (distribute_right _ _ _))
          (added_prefix _ _ _ _ _ hi)).eqTrans (((qadd_associative _ _ _).eqSymm.eqTrans
            (shuffle_four _ _ _ _)).eqTrans (qadd_congr (prefix_succ _ _ _).eqSymm (prefix_succ _ _ _).eqSymm)))
  have atL : Γ ⊢[PRAAx] addLaw C D z L L := by ipra_simpa_inst [sh, subst_addLaw] using all.allE L
  exact (congrAp3 prefixF (added_length C D L) (.eqRefl _) (.eqRefl _)).eqTrans
    ((atL.impE (le_refl _)).eqTrans (qadd_congr
      (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _)) (congrAp3 prefixF hD.eqSymm (.eqRefl _) (.eqRefl _))))

end LeanProofs.IPRA.Analysis.GaussianRationalDerivativeBuffers
