import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAddressComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleMatch

/-! # Read the supplemental columns through the address dictionary

The two packet tables may differ arbitrarily in their selected columns.
On every later column it suffices to know the effect of the dictionary
on the direct packet. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationPrefix (long)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianTranslatedNonconstant (recode recode_congr)
open RationalAddressMap (fixesLookup subst_fixesLookup)
open RationalArithmetic (select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W D L H N i m c k v G X r t j P Q : PTm n}

def dictionaryTail (W D P Q c k v G r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift v) ⟶ le (Syn.shift r) (var 0) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift c)) ⟶
      let read := fun B U => direct (Syn.shift (Syn.shift B)) U (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift G))
      let col := fun A => cell (Syn.shift (Syn.shift A)) (var 0) (var 1)
      read W (col Q) ≐ read W (read D (col P))))

ipra_subst dictionaryTail [Syn.shift_subst,Syn.subst_shift,subst_direct,subst_cell]

theorem fixed_tail (P c k v G r : PTm n) (ok : Γ ⊢[PRAAx] fixesLookup W D) :
    Γ ⊢[PRAAx] dictionaryTail W D P P c k v G r := by
  unfold dictionaryTail
  ipra_enter [hj,late,hp] with [ok] using [subst_direct,subst_cell,subst_fixesLookup]
  exact (direct_after _ _ _ ok).eqSymm

theorem reflected_tail (W A D P c k v G X r : PTm n) :
    Γ ⊢[PRAAx] dictionaryTail W (redirect A D) P (reflectedPackets A D P c v k G X r) c k v G r := by
  unfold dictionaryTail
  ipra_enter [hj,late,hp] using [subst_direct,subst_cell,subst_reflectedPackets,subst_redirect]
  ipra_scope [j,p] sh Δ shifting [A,D,P,k,G,X,r]
  have e := (reflected_at A' D' P' k' G' X' r' hp hj).eqTrans
    (select_zero _ _ _ (long _ _ late))
  ipra_rw [e] using [subst_direct]

theorem dictionary_book (labels : Γ ⊢[PRAAx] literalLabels W D L N m i)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G)
    (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j v)
    (fit : Γ ⊢[PRAAx] fitsLiteral N (cell H t j)) :
    let U := cell (book L H k G c v) (quo t k) j
    Γ ⊢[PRAAx] TerminalGeneratorCoordinate.direct (direct W (direct D U k G) k G) m i (rem t k) G ≐
      recode (cell H t j) := by
  intro U
  have a : Γ ⊢[PRAAx] U ≐ literalPacket L H k G (quo t k) j := by
    refine (table_lookup bookBody _ _ _ _ _ (class_lt ht) hj).eqTrans ?_
    ipra_eval [bookBody,subst_literalPacket]
  have b := (div_mod_at (x := t) (Common.pos_of_one_le
    (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ht)))).andE₁
  have h := GaussianScalarColumnSelection.cell_congr (.eqRefl H) b (.eqRefl j)
  ipra_rw [a] using [TerminalGeneratorCoordinate.subst_direct,subst_direct]
  ipra_rw [h] at fit using [subst_fitsLiteral]
  exact (dictionary_sum labels hn hg (slot_lt ht) fit).eqTrans (recode_congr h.eqSymm)

theorem tail_entry (X : PTm n)
    (tail : Γ ⊢[PRAAx] dictionaryTail W D P Q c k v G r)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) (ht : Γ ⊢[PRAAx] lt t (k*c)) :
    Γ ⊢[PRAAx] cell (addressTable W Q m i c k v G X r) t j ≐
      TerminalGeneratorCoordinate.direct (direct W (direct D (cell P (quo t k) j) k G) k G) m i (rem t k) G := by
  have hp := class_lt ht
  ipra_specialize tail at j as row with [hj,late] using [dictionaryTail,subst_cell,subst_direct,
    LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift']
  ipra_specialize row at (quo t k) as read with [hp] using [subst_cell,subst_direct]
  refine (extra_address _ _ _ _ _ _ _ _ _ _ _ _ _ ht hj late (.eqRefl _)).eqTrans ?_
  ipra_rw [read] using [TerminalGeneratorCoordinate.subst_direct]

#print axioms fixed_tail
#print axioms reflected_tail
#print axioms dictionary_book
#print axioms tail_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
