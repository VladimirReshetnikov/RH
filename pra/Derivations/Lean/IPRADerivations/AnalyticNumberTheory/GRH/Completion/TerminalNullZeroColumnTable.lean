import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullZeroColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceColumns

/-! # The zero column of the actual count table

Only the long orders, weights and the action on labels are inputs.
The singleton, column and box counts follow from the coded table,
with the same offsets at both ends and no restriction on marks. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open PrimeRemainderPlaceWeights (placeWeight subst_placeWeight zeroAllowance off_le)
open TerminalOriginalPrimeGain (partner)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask subst_selected)
open TerminalGainSelectedCount (members)
open TerminalNullChoice (siteCaps subst_siteCaps opposite_at_zero minus_of_members)
open TerminalNullChoice.Stage (table table_at column_reads level baseShift columnOffset boxOffset
  subst_table subst_level subst_baseShift subst_columnOffset subst_boxOffset)

variable {k : ℕ} {Γ : List (Fm PTm k)}

def weightAt (A W labels q places x N b s : PTm k) :=
  let τ := entry labels s
  entry A s ≐ classOneMask q τ*(x*b) ⋏ entry W s ≐ placeWeight (TerminalOriginalPrimeGain.selected places τ) x N b

ipra_subst weightAt [subst_entry,subst_classOneMask,subst_selected,subst_placeWeight]

def weightRows (A W labels q places x N b Q : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift Q) ⟶ weightAt (Syn.shift A) (Syn.shift W) (Syn.shift labels)
    (Syn.shift q) (Syn.shift places) (Syn.shift x) (Syn.shift N) (Syn.shift b) (var 0))

ipra_subst weightRows [Syn.shift_subst,Syn.subst_shift,subst_weightAt]

/-- `Q` counts sites and `D` is the conductor used for the label action. -/
def labelRoute (R labels Q D p e : PTm k) : Fm PTm k :=
  let t := entry (Syn.shift R) (var 0)
  .all (lt (var 0) (Syn.shift Q) ⟶ lt t (Syn.shift Q) ⋏
    entry (Syn.shift labels) t ≐ partner (Syn.shift D) (Syn.shift p) (Syn.shift e)
      (entry (Syn.shift labels) (var 0)))

theorem site_caps_of_table {A W labels q places x N b m h j g Q s : PTm k} (M : PTm k)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (reads : Γ ⊢[PRAAx] weightRows A W labels q places x N b Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] siteCaps (entry M s) (entry (table A W m h j g Q) s) (level m h j)
      (entry labels s) q places x N b m (columnOffset m h j g) (boxOffset m h j g) := by
  have pair : Γ ⊢[PRAAx] weightAt A W labels q places x N b s := by
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  ipra_rw [table_at _ _ _ _ _ _ _ _ hs] using [subst_siteCaps]
  have a := column_reads (entry A s) (entry W s) m h j g (entry M s) hm hh room
  have kept := le_congr a.andE₁.eqSymm (Common.mul_one_right (entry A s))
    (mul_le_mul_left (entry A s) (Common.eqb_le_one (entry M s) zero))
  exact .andI (le_congr (.eqRefl _) pair.andE₁ kept)
    (.andI (le_congr a.andE₂.andE₁.eqSymm (congrAdd pair.andE₂ (.eqRefl _)) (le_refl _))
      (le_congr a.andE₂.andE₂.eqSymm (congrAdd (congrMul (.eqRefl _) pair.andE₂) (.eqRefl _)) (le_refl _)))

theorem zero_rows_of_table {A W R labels q places x N b m h g Q D p e : PTm k} (M j : PTm k)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hD : Γ ⊢[PRAAx] le one D) (div : Γ ⊢[PRAAx] dvd q D) (he : Γ ⊢[PRAAx] e ≐ zero)
    (reads : Γ ⊢[PRAAx] weightRows A W labels q places x N b Q)
    (route : Γ ⊢[PRAAx] labelRoute R labels Q D p e) :
    Γ ⊢[PRAAx] zeroRows M (table A W m h j g Q) R (level m h j) Q labels q places x N b m
      (columnOffset m h j g) (boxOffset m h j g) := by
  ipra_enter [hs] with [hm,hh,room,hD,div,he,reads]
    using [subst_weightRows,subst_level,subst_table,subst_baseShift,subst_columnOffset,subst_boxOffset,dvd,rem]
  have link := route.allOpen.wk.impE hs
  exact .andI (opposite_at_zero _ _ _ _ _ _ hD div he link.andE₂)
    (.andI (site_caps_of_table (j := Syn.shift j) (Syn.shift M) hm hh room reads hs)
      (site_caps_of_table (j := Syn.shift j) (Syn.shift M) hm hh room reads link.andE₁))

theorem table_zero_sum {A W R labels q places x N b m h g Q D p e : PTm k} (M j : PTm k)
    (hm : Γ ⊢[PRAAx] lt one m) (hh : Γ ⊢[PRAAx] le one h)
    (room : Γ ⊢[PRAAx] le (baseShift m h) (succ two*g))
    (hq : Γ ⊢[PRAAx] le (num 3) q) (hD : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd q D) (he : Γ ⊢[PRAAx] e ≐ zero)
    (hx : Γ ⊢[PRAAx] le one x) (hn : Γ ⊢[PRAAx] le x N)
    (rows : Γ ⊢[PRAAx] members q D places)
    (reads : Γ ⊢[PRAAx] weightRows A W labels q places x N b Q)
    (route : Γ ⊢[PRAAx] labelRoute R labels Q D p e) :
    Γ ⊢[PRAAx] le (zeroSum M (table A W m h j g Q) R (level m h j) Q)
      (Q*zeroAllowance x N b m (columnOffset m h j g) (boxOffset m h j g)) :=
  zero_sum_le (off_le b hx hn) hq (minus_of_members rows)
    (zero_rows_of_table M j hm hh room hD div he reads route)

#print axioms site_caps_of_table
#print axioms zero_rows_of_table
#print axioms table_zero_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
