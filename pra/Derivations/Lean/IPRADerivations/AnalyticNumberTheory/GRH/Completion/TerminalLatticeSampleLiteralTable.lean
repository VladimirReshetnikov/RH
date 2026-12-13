import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteralSum

/-! Realize every entry of an integral matrix by direct packets
on the shared list. The linear row address used by the class
stack is recovered by quotient and remainder. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianTranslatedNonconstant (recode recode_congr recode_canonical recode_eq subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bookBody : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  literalPacket (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (var 1)

def book (L H k G c w : PTm n) := table bookBody c w (pairT (pairT L H) (pairT k G))

ipra_subst book [subst_table]

variable (F m L N u i H k G c w X : PTm n)

theorem book_entry (t j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] le one G) (ht : Γ ⊢[PRAAx] lt t (k*c)) (hj : Γ ⊢[PRAAx] lt j w)
    (h : Γ ⊢[PRAAx] fitsLiteral N (cell H t j)) :
    let W := pool F m (library L m N) u
    Γ ⊢[PRAAx] cell (addressTable W (book L H k G c w) m i c k w G X zero) t j ≐ recode (cell H t j) := by
  intro W
  have a : Γ ⊢[PRAAx] cell (book L H k G c w) (quo t k) j ≐ literalPacket L H k G (quo t k) j := by
    refine (table_lookup bookBody _ _ _ _ _ (class_lt ht) hj).eqTrans ?_
    ipra_eval [bookBody,subst_literalPacket]
  refine (extra_address _ _ _ _ _ _ _ _ _ _ _ _ _ ht hj (zero_le _) a).eqTrans ?_
  have b := (div_mod_at (x := t) (Common.pos_of_one_le
    (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ht)))).andE₁
  have r := GaussianScalarColumnSelection.cell_congr (.eqRefl H) b (.eqRefl j)
  refine Prf.eqTrans (literal_sum F m L N u i H k G (quo t k) j (rem t k) hi hn hg (slot_lt ht) ?_)
    (recode_congr r.eqSymm)
  ipra_rw [r.eqSymm] using [subst_fitsLiteral]
  exact h

def fitsRow (H t w N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift w) ⟶ fitsLiteral (Syn.shift N) (cell (Syn.shift H) (Syn.shift t) (var 0)))

ipra_subst fitsRow [Syn.subst_shift,Syn.shift_subst,subst_fitsLiteral,subst_cell]

def fitsBook (H R w N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ fitsRow (Syn.shift H) (var 0) (Syn.shift w) (Syn.shift N))

ipra_subst fitsBook [Syn.subst_shift,Syn.shift_subst,subst_fitsRow]

theorem fits_at {H R w N t j : PTm n} (h : Γ ⊢[PRAAx] fitsBook H R w N)
    (ht : Γ ⊢[PRAAx] lt t R) (hj : Γ ⊢[PRAAx] lt j w) :
    Γ ⊢[PRAAx] fitsLiteral N (cell H t j) := by
  ipra_specialize h at t as row with [ht] using [fitsBook,subst_fitsRow]
  ipra_elim row at j with [hj] using [fitsRow,subst_fitsLiteral,subst_cell]

theorem book_table (hi : Γ ⊢[PRAAx] lt i m) (hn : Γ ⊢[PRAAx] le one N)
    (hg : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] fitsBook H (k*c) w N) :
    let W := pool F m (library L m N) u
    Γ ⊢[PRAAx] coefficientAgreement (addressTable W (book L H k G c w) m i c k w G X zero) H (k*c) w := by
  dsimp only
  unfold coefficientAgreement equalRow
  ipra_enter [ht,hj] with [hi,hn,hg,h] using [subst_addressTable,subst_pool,subst_library,subst_book,
    subst_recode,subst_cell,subst_fitsBook]
  have e := fits_at h ht hj
  exact (recode_congr (book_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hn hg ht hj e)).eqTrans
    (recode_eq _ (recode_canonical _))

#print axioms book_entry
#print axioms book_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
