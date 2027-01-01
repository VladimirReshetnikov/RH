import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMultinomialRow
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! # The multinomial theorem for Gaussian rationals

Expand a power of a finite sum using a single array of radix addresses.
At each step, its coefficient at address e is obtained by summing over
the last letter. Conversely, fixing the last letter shifts the previous
array by the corresponding place value. Both ends of this shift are
zero where needed, so the array can retain the same width at every step. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.GaussianMultinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power powerF power_zero power_succ)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (rowFirst column columnBody row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T N t v : PTm n}

def entries : PTm 2 := entry (var 1) (var 0)

theorem entries_at (X i : PTm n) : Γ ⊢[PRAAx] inst2 entries i X ≐ entry X i := by
  ipra_eval! [entries,subst_entry]

def shifts : PTm 3 :=
  let y := sndT (var 2)
  shifted (fstT (var 2)) (fstT y) (fstT (sndT y)) (var 0) (sndT (sndT y)) (var 1)

theorem shifts_at (X T N t e v : PTm n) :
    Γ ⊢[PRAAx] inst3 shifts e v (params X T N t) ≐ shifted X T N e t v := by
  ipra_eval! [shifts,params,subst_shifted]

theorem expansion_rows (X N : PTm n) (room : Γ ⊢[PRAAx] le (succ t) T) :
    Γ ⊢[PRAAx] expansion X T N (succ t) ≐
      rowFirst shifts (pw (succ T) N) N (params X T N t) := by
  ipra_qsum_congr [_he] with [room] using [expansion,subst_params]
  refine (terms_at _ _ _ _ _).eqTrans (Prf.eqSymm ?_)
  refine row_sum _ _ _ _ _ room ?_
  ipra_enter [_hv] using [subst_params]
  rw [← GaussianRationalFubini.row_body_at]
  exact (row_entry _ _ _ _).eqTrans (shifts_at _ _ _ _ _ _)

/-- For each last letter, extending the sum by one place value appends
zeros. Deleting the initial zeros then restores the original index range. -/
theorem column_sum (X : PTm n) (hv : Γ ⊢[PRAAx] lt v N)
    (room : Γ ⊢[PRAAx] le (succ t) T) :
    Γ ⊢[PRAAx] column shifts v (pw (succ T) N) (params X T N t) ≐
      qmul (expansion X T N t) (entry X v) := by
  have tail : Γ ⊢[PRAAx]
      column shifts v (pw (succ T) v + pw (succ T) N) (params X T N t) ≐
      column shifts v (pw (succ T) N) (params X T N t) := by
    ipra_qsum_cut from (le_add_left (pw (succ T) N) (pw (succ T) v)) [_he,lo]
      with [hv,room] using [subst_params]
    exact (shifts_at _ _ _ _ _ _).eqTrans (shifted_suffix _ hv room lo)
  have head : Γ ⊢[PRAAx]
      column shifts v (pw (succ T) v + pw (succ T) N) (params X T N t) ≐
      sum (offB (columnBody shifts)) (pw (succ T) N)
        (pairT (pw (succ T) v) (pairT v (params X T N t))) := by
    ipra_qsum_cut [he] using [subst_params]
    exact (shifts_at _ _ _ _ _ _).eqTrans (shifted_prefix _ _ _ he)
  refine tail.eqSymm.eqTrans (head.eqTrans ?_)
  ipra_qsum_congr [_he] with [hv,room] using [expansion,subst_params,subst_entry]
  exact (shifts_at _ _ _ _ _ _).eqTrans ((shifted_term _ _ hv room).eqTrans
    (qmul_congr (terms_at _ _ _ _ _).eqSymm (.eqRefl _)))

theorem expansion_succ (X N : PTm n) (room : Γ ⊢[PRAAx] le (succ t) T) :
    Γ ⊢[PRAAx] expansion X T N (succ t) ≐ qmul (expansion X T N t) (sum entries N X) := by
  refine (expansion_rows X N room).eqTrans ?_
  ipra_qsum_fubini
  ipra_qsum_congr [hv] with [room] using [subst_params,subst_expansion]
  exact (column_sum _ hv room).eqTrans (qmul_congr (.eqRefl _) (entries_at _ _).eqSymm)

theorem multinomial (X N : PTm n) (room : Γ ⊢[PRAAx] le t T) :
    Γ ⊢[PRAAx] expansion X T N t ≐ power (sum entries N X) t := by
  ipra_induct_upto t using [subst_expansion,subst_power,subst_sum]
  · exact (expansion_zero _ _ _).eqTrans (power_zero _).eqSymm
  · ipra_step [ih,hi] with [room] using [subst_expansion,subst_power,subst_sum]
    exact (expansion_succ _ _ (le_trans hi room)).eqTrans
      ((qmul_congr ih (.eqRefl _)).eqTrans (power_succ _ _).eqSymm)

theorem multinomial_of_entries (A : PTm 2) (X N x : PTm n) (room : Γ ⊢[PRAAx] le t T)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift X) (var 0) ≐ inst2 A (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] expansion X T N t ≐ power (sum A N x) t := by
  refine (multinomial X N room).eqTrans (congrAp2 powerF (.eqRefl _) ?_)
  ipra_qsum_congr [hi]
  exact (entries_at _ _).eqTrans (h.allOpen.wk.impE hi)

#print axioms entries_at
#print axioms shifts_at
#print axioms expansion_rows
#print axioms column_sum
#print axioms expansion_succ
#print axioms multinomial
#print axioms multinomial_of_entries

end LeanProofs.IPRA.Analysis.GaussianMultinomial
