import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityTotal

/-! Transpose the odd parity array and add the two finite products cell by cell, in the order of the named parity determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTranspose

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open GaussianRationalFubini (rowFirst rowBody rowSumBody row_entry row_sum_at)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiSigmaParityProgram (Op parameters subst_parameters plane plane_at)
open TerminalVacuumJacobiSigmaParityCut (skew)
open TerminalVacuumJacobiSigmaParityRadius (width subst_width)
open TerminalVacuumJacobiSigmaParityReindex (fourSum four_congr centered transformed matrices)
local notation "AB" => GaussianRationalFiniteSum.addBody
local notation "pack" => TerminalVacuumJacobiSigmaParityCut.args
local notation "inner" => TerminalVacuumJacobiSigmaParityCut.innerBody
local notation "outer" => TerminalVacuumJacobiSigmaParityCut.outerBody
open GaussianRationalFubini (columnFirst columnBody columnSumBody column_entry column_sum_at fubini)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open TerminalVacuumJacobiSigmaParityCell (value)
open TerminalVacuumJacobiSigmaParityTotal (reindex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evenMatrix := plane (.product false)
def oddMatrix := plane (.product true)
def rawBody := AB (rowBody evenMatrix) (columnBody oddMatrix)
def rawRows : PTm 2 := sum rawBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
def rawSum (L x : PTm n) := sum rawRows (count L) (pairT (count L) x)
ipra_subst rawSum [subst_count]

theorem raw_at (p q N c e L H i j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst2 rawBody j (pairT i (parameters p q N c e L H a b r s)) ≐
      qadd (value false p q N c e L i j a b r s) (value true p q N c e L j i a b r s) := by
  unfold rawBody
  rw [GaussianRationalFiniteSum.inst2_addBody]
  exact qadd_congr
    ((row_entry evenMatrix _ _ _).eqTrans (plane_at (.product false) p q N c e L H i j a b r s))
    ((column_entry oddMatrix _ _ _).eqTrans (plane_at (.product true) p q N c e L H j i a b r s))

theorem rows_at (D i x : PTm n) :
    Γ ⊢[PRAAx] inst2 rawRows i (pairT D x) ≐ sum rawBody D (pairT i x) := by
  simp only [inst2,rawRows,GaussianRationalFiniteSum.subst_sum,subst_fstT,subst_pairT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact GaussianRationalFiniteSum.sum_index_congr _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem transpose (L x : PTm n) : Γ ⊢[PRAAx] transformed L x ≐ rawSum L x := by
  let D := count L
  have first := qadd_congr (Γ := Γ) (Prf.eqRefl (rowFirst evenMatrix D D x))
    (GaussianRationalFubini.fubini oddMatrix D D x)
  refine first.eqTrans ((GaussianRationalFiniteSum.sum_add
    (rowSumBody evenMatrix) (columnSumBody oddMatrix) D (pairT D x)).eqSymm.eqTrans ?_)
  change Γ ⊢[PRAAx] sum (AB (rowSumBody evenMatrix) (columnSumBody oddMatrix)) D (pairT D x) ≐ sum rawRows D (pairT D x)
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hi]
  ipra_scope i sh Δ
  have z := qadd_congr (row_sum_at (Γ := Δ) evenMatrix i (sh D) (sh x))
    (column_sum_at oddMatrix i (sh D) (sh x))
  simp only [GaussianRationalFubini.row_sum_body_at,GaussianRationalFubini.column_sum_body_at] at z
  exact z.eqTrans ((GaussianRationalFiniteSum.sum_add
    (rowBody evenMatrix) (columnBody oddMatrix) (sh D) (pairT i (sh x))).eqSymm.eqTrans
      (rows_at _ _ _).eqSymm)

theorem skew_sum (p q N c e L H : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (fit : Γ ⊢[PRAAx] le (width N L b s) H) :
    Γ ⊢[PRAAx] skew p q N c e L H a b r s ≐ rawSum L (parameters p q N c e L H a b r s) :=
  (reindex _ _ _ _ _ _ _ _ _ _ _ hN hH fit).eqTrans (transpose _ _)

#print axioms raw_at
#print axioms rows_at
#print axioms transpose
#print axioms skew_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityTranspose
