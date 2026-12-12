import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSampleMass

/-! Recover a trial index by bounded search on its canonical
column. We require distinct lattice vectors, so recodings of a
single rational entry cannot contribute additional trials. -/

set_option autoImplicit false
set_option maxHeartbeats 155000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianTranslatedNonconstant (recode subst_recode)
open SpreadNeighborColumn (canonical subst_canonical at_entry_zero)
open SpreadNeighborAnchor (search test test_at subst_search)
open SpreadNeighborCancellation (equal)
open SpreadNeighborUniqueness (uniqueAt identify)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def keys (U : PTm 2) (dim : PTm 1) : PTm 2 :=
  canonical (inst2 U (var 0) (var 1)) (inst1 dim (sndT (var 1)))

def decoder (U Q : PTm 2) (dim : PTm 1) : PTm 2 :=
  search (keys U dim) (inst2 Q (fstT (var 1)) (sndT (var 1))) (var 1) (var 0)

theorem keys_at (U : PTm 2) (dim : PTm 1) (j t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (keys U dim) j (pairT t y) ≐
      canonical (inst2 U j (pairT t y)) (inst1 dim y) := by
  ipra_eval [keys,subst_inst1,subst_canonical]

theorem decoder_at (U Q : PTm 2) (dim : PTm 1) (X t y : PTm n) :
    Γ ⊢[PRAAx] inst2 (decoder U Q dim) X (pairT t y) ≐
      search (keys U dim) (inst2 Q t y) (pairT t y) X := by
  change Γ ⊢[PRAAx] Syn.subst ![X,pairT t y] (decoder U Q dim) ≐ _
  simp only [decoder,subst_search,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2,subst_search]

theorem column_equal {X Y N : PTm n} (h : Γ ⊢[PRAAx] canonical X N ≐ canonical Y N) :
    Γ ⊢[PRAAx] equal X Y N one := by
  ipra_enter [hi] with [h] using [subst_canonical]
  ipra_enter [hj] with [h,hi] using [subst_canonical]
  ipra_rw [le_antisymm (Common.le_of_lt_succ hj) (zero_le _)] using [subst_cell,subst_recode]
  refine (at_entry_zero _ hi).eqSymm.eqTrans (Prf.eqTrans ?_ (at_entry_zero _ hi))
  ipra_rw [h] using [subst_cell]

theorem recovered {U Q : PTm 2} {dim : PTm 1} {t y j : PTm n}
    (hj : Γ ⊢[PRAAx] lt j (inst2 Q t y))
    (h : Γ ⊢[PRAAx] uniqueAt U (inst1 dim y) one (inst2 Q t y) (pairT t y) j) :
    Γ ⊢[PRAAx] inst2 (decoder U Q dim) (canonical (inst2 U j (pairT t y)) (inst1 dim y))
      (pairT t y) ≐ j := by
  let x := pairT t y
  let c := canonical (inst2 U j x) (inst1 dim y)
  let k := keys U dim
  have z := ((test_at (Γ := Γ) k j x c).eqTrans
    (congrMonus (.eqRefl one) (eqb_of_eq (keys_at U dim _ _ _)))).eqTrans (monus_self _)
  have r := Search.search_found (f := test k) z hj
  have e := Common.eq_of_eqb_compl_zero ((test_at k _ _ _).eqSymm.eqTrans r.andE₂.andE₁)
  exact (decoder_at _ _ _ _ _ _).eqTrans
    (identify h r.andE₁ (column_equal ((keys_at U dim _ _ _).eqSymm.eqTrans e)))

#print axioms recovered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellSampling
