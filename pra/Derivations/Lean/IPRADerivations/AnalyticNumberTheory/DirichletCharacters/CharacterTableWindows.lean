import IPRADerivations.Algebra.GroupAlgebra.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows

/-!
# Character tables as weighted windows

A character row supported on units already contains the table's unit
indicator. Removing it leaves a periodic coefficient times the weight.
When the prefix through `N` is removed from the sum through `M`, both the
coefficient and the weight start at `N+1`. The modulus `q`, the character
parameter `t` and the weight parameter `z` can be chosen independently.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {k : Nat} {Γ : List (Fm PTm k)}

ipra_subst charCarriesUnits

/-- Move the residue support hypothesis under one binder. -/
theorem shift_char_carries_units (χ : PTm 2) {q t : PTm k}
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) :
    Γ.map Fm.shift ⊢[PRAAx] charCarriesUnits χ (Syn.shift q) (Syn.shift t) := by
  simpa only [Fm.shift, subst_charCarriesUnits, Syn.shift] using hu.shift

/-- Read the unit indicator at the original index instead of its residue. -/
theorem evaluator_support_at (χ : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) (n : PTm k) :
    Γ ⊢[PRAAx] inst2 χ (rem n q) t ≐ eqb (gcd n q) one * inst2 χ (rem n q) t := by
  have hp := Common.pos_of_one_le hq
  refine Prf.eqTrans ?_ (congrMul ((et_unit_at (rem n q) q).eqTrans
    (Common.congrEqb (Multiplicative.gcd_rem hp n) (.eqRefl _))) (.eqRefl _))
  ipra_elim hu at (rem n q) with [Multiplicative.rem_lt' hp n] using [subst_inst2]

/-- The unit bit in a table summand is redundant if the coefficient already carries it. -/
theorem table_series_at (χ G : PTm 2) (i q z t : PTm k)
    (hu : Γ ⊢[PRAAx] inst2 χ (rem (succ i) q) t ≐
      eqb (gcd (succ i) q) one * inst2 χ (rem (succ i) q) t) :
    Γ ⊢[PRAAx] inst2 (tabSerB G χ) i (pairT q (pairT z t)) ≐
      inst2 G (succ i) z * inst2 χ (rem (succ i) q) t :=
  (et_ser_at G χ i q z t).eqTrans
    ((etl_ring_uwx _ _ _).eqTrans (congrMul (.eqRefl _) hu.eqSymm))

/-- The table term at offset `N+i` is term `i` of the window starting at `N+1`. -/
theorem table_suffix_at (χ G : PTm 2) (i N q z t : PTm k)
    (hu : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) q) t ≐
      eqb (gcd (succ (N + i)) q) one * inst2 χ (rem (succ (N + i)) q) t) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB G χ)) i (pairT N (pairT q (pairT z t))) ≐
      inst2 (tailB χ G) i (pairT (pairT (succ N) (pairT q t)) (pairT (succ N) z)) :=
  (offB_at (tabSerB G χ) i N (pairT q (pairT z t))).eqTrans
    ((table_series_at χ G (N + i) q z t hu).eqTrans (tailB_at_succ χ G i N q t z).eqSymm)

/-- Split a unit-supported table row at `N`. Its suffix starts at `N+1`. -/
theorem real_table_split (χ G : PTm 2) {q t M N : PTm k} (z : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t)
    (h : Γ ⊢[PRAAx] le N M) :
    let y := pairT q (pairT z t)
    Γ ⊢[PRAAx] ap2 (sumF (tabSerB G χ)) M y ≐ ap2 (sumF (tabSerB G χ)) N y +
      ap2 (sumF (tailB χ G)) (monus M N) (pairT (pairT (succ N) (pairT q t)) (pairT (succ N) z)) := by
  intro y
  let f := tabSerB G χ
  refine (congrAp2 (sumF f) (eq_add_of_le h) (.eqRefl _)).eqTrans
    ((sum_split f N (monus M N) y).eqTrans (congrAdd (.eqRefl _) (sum_congr_bounded _ _ _ _ _ ?_)))
  ipra_enter [_hi] with [hq] using [y, subst_pairT]
  exact table_suffix_at χ G (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift z) (Syn.shift t)
    (evaluator_support_at χ hq (shift_char_carries_units χ hu).wk _)

/-- Removing the common prefix leaves a single weighted window. Its signed
mass is bounded by the number of entries of one sign per period times the
first omitted weight. This holds at any pair of cutoffs. -/
theorem real_table_cauchy_count (P D G : PTm 2) {q t M N : PTm k} (z : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] charCarriesUnits P q t) (hd : Γ ⊢[PRAAx] charCarriesUnits D q t)
    (hm : Γ ⊢[PRAAx] ap2 (sumF P) q t ≐ ap2 (sumF D) q t)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (h : Γ ⊢[PRAAx] le N M) :
    let p (Y : PTm k) := evP (tabB G) (zero : PTm 2) P D q (tabPar Y q z) t
    let d (Y : PTm k) := evM (tabB G) (zero : PTm 2) P D q (tabPar Y q z) t
    Γ ⊢[PRAAx] le (AbsDiff.absd (p M + d N) (d M + p N))
      (ap2 (sumF D) q t * inst2 G (succ N) z) := by
  have table := fun Y => tab_eval G P D (N := Y) (y := z) (t := t) hq
  have split := cps_absd_cut ((table M).andE₁.eqTrans ((real_table_split P G z hq hp h).eqTrans
      (congrAdd (table N).andE₁.eqSymm (.eqRefl _))))
    ((table M).andE₂.eqTrans ((real_table_split D G z hq hd h).eqTrans
      (congrAdd (table N).andE₂.eqSymm (.eqRefl _))))
  exact le_congr split.eqSymm (.eqRefl _)
    (window_tail_count P D G (Common.pos_of_one_le hq) hm hG (succ N) (monus M N))

#print axioms real_table_split
#print axioms real_table_cauchy_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
