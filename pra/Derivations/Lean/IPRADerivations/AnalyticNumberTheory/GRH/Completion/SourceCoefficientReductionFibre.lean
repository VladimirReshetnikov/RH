import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTable
import IPRADerivations.Foundations.FilteredEnumerationCode

/-!
# The colour fibres of the source rows as primitive recursive terms

For a packed shape `S`, a row count `q` and a column `j`, the fibre of the column is the increasing
list of the global rows below `q` whose colour is the colour of the column. `fibreSize S q j` is its
length and `fibreRows S q j` is its sequence code. Both are terms in `S`, `q`, `j`; nothing is read
from Lean data.

Laws, for arbitrary terms in an arbitrary context:

* `fibre_size_zero`, `fibre_size_succ_of_colour`, `fibre_size_succ_of_other`, `fibre_size_le`:
  the recurrence of the size in the row count;
* `fibre_row_below`, `fibre_row_colour`, `fibre_row_listed`, `fibre_rows_increasing`: the list
  contains exactly the rows of the colour below `q`, in increasing order;
* `fibre_row_succ_old`, `fibre_row_succ_new`: passing from `q` to `q + 1` keeps the old entries and,
  when row `q` has the colour, appends `q` at the end.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionFibre

open_ipra
open LeanProofs.IPRA.Signum (sg_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank_zero rank_succ rank_mono sel_spec sel_rank eqK eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode
  (count list list_length list_lookup entry_bound entry_valid listed increasing count_le sel_congr)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open TerminalSourceFamilyTable (rowColours columnColours)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowColourAt : PTm 2 := entry (fstT (var 1)) (var 0)

private def wantedColour : PTm 2 := sndT (var 1)

/-- The retention test: row `var 0` has the colour stored in the second component of the data. -/
def colourMask : PTm 2 := eqK rowColourAt wantedColour

/-- The data of the retention test: the row colour list and the colour of column `j`. -/
def colourData (S j : PTm n) : PTm n := pairT (rowColours S) (entry (columnColours S) j)

ipra_subst colourData

/-- The number of rows below `q` that have the colour of column `j`. -/
def fibreSize (S q j : PTm n) : PTm n := count colourMask q (colourData S j)

/-- The increasing list of the rows below `q` that have the colour of column `j`. -/
def fibreRows (S q j : PTm n) : PTm n := list colourMask q (colourData S j)

ipra_subst fibreSize
ipra_subst fibreRows

private theorem row_colour_at (S j x : PTm n) :
    Γ ⊢[PRAAx] inst2 rowColourAt x (colourData S j) ≐ entry (rowColours S) x := by
  simpa [rowColourAt, colourData, inst2] using
    entry_congr (fst_pair (Γ := Γ) (rowColours S) (entry (columnColours S) j)) (.eqRefl x)

private theorem wanted_colour_at (S j x : PTm n) :
    Γ ⊢[PRAAx] inst2 wantedColour x (colourData S j) ≐ entry (columnColours S) j := by
  simpa [wantedColour, colourData, inst2] using snd_pair (Γ := Γ) (rowColours S) (entry (columnColours S) j)

/-- A row of the column's colour passes the retention test. -/
theorem kept_of_colour (S j x : PTm n)
    (h : Γ ⊢[PRAAx] entry (rowColours S) x ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] neg (inst2 colourMask x (colourData S j) ≐ zero) :=
  eqK_ne rowColourAt wantedColour
    ((row_colour_at S j x).eqTrans (h.eqTrans (wanted_colour_at S j x).eqSymm))

/-- A row that passes the retention test has the column's colour. -/
theorem colour_of_kept (S j x : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 colourMask x (colourData S j) ≐ zero)) :
    Γ ⊢[PRAAx] entry (rowColours S) x ≐ entry (columnColours S) j :=
  (row_colour_at S j x).eqSymm.eqTrans
    ((eq_of_eqK rowColourAt wantedColour h).eqTrans (wanted_colour_at S j x))

theorem fibre_rows_length (S q j : PTm n) :
    Γ ⊢[PRAAx] length (fibreRows S q j) ≐ fibreSize S q j :=
  list_length _ _ _

theorem fibre_size_zero (S j : PTm n) : Γ ⊢[PRAAx] fibreSize S zero j ≐ zero :=
  rank_zero colourMask (colourData S j)

/-- A row of the column's colour increases the fibre size by one. -/
theorem fibre_size_succ_of_colour (S q j : PTm n)
    (h : Γ ⊢[PRAAx] entry (rowColours S) q ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] fibreSize S (succ q) j ≐ succ (fibreSize S q j) :=
  (rank_succ colourMask q (colourData S j)).eqTrans
    ((congrAdd (.eqRefl _) (sg_of_ne (kept_of_colour S j q h))).eqTrans (succ_eq_add_one _).eqSymm)

/-- A row of another colour leaves the fibre size unchanged. -/
theorem fibre_size_succ_of_other (S q j : PTm n)
    (h : Γ ⊢[PRAAx] neg (entry (rowColours S) q ≐ entry (columnColours S) j)) :
    Γ ⊢[PRAAx] fibreSize S (succ q) j ≐ fibreSize S q j :=
  (rank_succ colourMask q (colourData S j)).eqTrans
    ((congrAdd (.eqRefl _) ((congrMonus (.eqRefl _) (congrMonus (.eqRefl _)
      (.orE (eq_or_ne (inst2 colourMask q (colourData S j)) zero) Prf.hyp0
        (.botE _ (.impE h.wk (colour_of_kept S j q Prf.hyp0)))))).eqTrans sg_zero)).eqTrans (add_zero _))

/-- The fibre has at most as many rows as the row count. -/
theorem fibre_size_le (S q j : PTm n) : Γ ⊢[PRAAx] le (fibreSize S q j) q :=
  count_le _ _ _

/-- The fibre size does not decrease with the row count. -/
theorem fibre_size_mono (S q q' j : PTm n) (h : Γ ⊢[PRAAx] le q q') :
    Γ ⊢[PRAAx] le (fibreSize S q j) (fibreSize S q' j) :=
  rank_mono colourMask h (colourData S j)

/-- Every listed row lies below the row count. -/
theorem fibre_row_below (S q j k : PTm n) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] lt (entry (fibreRows S q j) k) q :=
  entry_bound _ _ _ k hk

/-- Every listed row has the colour of the column. -/
theorem fibre_row_colour (S q j k : PTm n) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] entry (rowColours S) (entry (fibreRows S q j) k) ≐ entry (columnColours S) j :=
  colour_of_kept S j _ (entry_valid _ _ _ k hk)

/-- Every row below the row count with the colour of the column is listed, at the position given by
the size of the fibre below it. -/
theorem fibre_row_listed (S q j g : PTm n) (hg : Γ ⊢[PRAAx] lt g q)
    (h : Γ ⊢[PRAAx] entry (rowColours S) g ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] lt (fibreSize S g j) (fibreSize S q j) ⋏
      entry (fibreRows S q j) (fibreSize S g j) ≐ g :=
  listed _ _ _ g hg (kept_of_colour S j g h)

/-- The listed rows increase strictly with their position. -/
theorem fibre_rows_increasing (S q j k k' : PTm n) (hk : Γ ⊢[PRAAx] lt k k')
    (hk' : Γ ⊢[PRAAx] lt k' (fibreSize S q j)) :
    Γ ⊢[PRAAx] lt (entry (fibreRows S q j) k) (entry (fibreRows S q j) k') :=
  increasing _ _ _ k k' hk hk'

/-- The position of a listed row is the size of the fibre below that row. -/
theorem fibre_size_at_row (S q j k : PTm n) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] fibreSize S (entry (fibreRows S q j) k) j ≐ k :=
  (congrAp2 _ (list_lookup colourMask q (colourData S j) k hk) (.eqRefl _)).eqTrans
    (sel_spec colourMask (P := q) (p := colourData S j) hk).andE₂.andE₂

/-- A larger row count keeps the entries of the fibre list at their positions. -/
theorem fibre_row_stable (S q q' j k : PTm n) (hq : Γ ⊢[PRAAx] le q q')
    (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] entry (fibreRows S q' j) k ≐ entry (fibreRows S q j) k :=
  let p := colourData S j
  let spec := sel_spec colourMask (P := q) (p := p) hk
  (list_lookup colourMask q' p k (lt_of_lt_of_le hk (fibre_size_mono S q q' j hq))).eqTrans
    (((sel_congr colourMask spec.andE₂.andE₂.eqSymm (.eqRefl q') (.eqRefl p)).eqTrans
      (sel_rank colourMask (lt_of_lt_of_le spec.andE₁ hq) spec.andE₂.andE₁)).eqTrans
      (list_lookup colourMask q p k hk).eqSymm)

/-- Passing to the next row count keeps the old entries of the fibre list. -/
theorem fibre_row_succ_old (S q j k : PTm n) (hk : Γ ⊢[PRAAx] lt k (fibreSize S q j)) :
    Γ ⊢[PRAAx] entry (fibreRows S (succ q) j) k ≐ entry (fibreRows S q j) k :=
  fibre_row_stable S q (succ q) j k (le_succ_self q) hk

/-- When row `q` has the colour of the column, it is the last entry of the next fibre list. -/
theorem fibre_row_succ_new (S q j : PTm n)
    (h : Γ ⊢[PRAAx] entry (rowColours S) q ≐ entry (columnColours S) j) :
    Γ ⊢[PRAAx] entry (fibreRows S (succ q) j) (fibreSize S q j) ≐ q :=
  (fibre_row_listed S (succ q) j q (Order.lt_succ_of_le (le_refl q)) h).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionFibre
