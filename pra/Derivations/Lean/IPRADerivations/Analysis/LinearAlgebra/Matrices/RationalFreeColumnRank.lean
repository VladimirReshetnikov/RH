import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedColumnSeparation
import IPRADerivations.Foundations.BoundedInverse

/-! # Rank bound for a free action preserving the columns

For each column, list N distinct positions carrying the same rational
column. Lists for different selected basis columns are disjoint.
This proves the rank bound directly, without group multiplication or
a choice of orbit representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse
open private distinctRow from IPRADerivations.Foundations.BoundedInverse
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (absorbIdx subst_absorbIdx subst_absorbRank colVec subst_colVec)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {G W m k N z i j a b : PTm n}

def copiesAt (F : PTm 2) (W m k N z i : PTm n) :=
  let u := pairT i z
  boundedInto F N k u ⋏ boundedInjective F N u ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶
      matEq (colVec (Syn.shift W) (Syn.shift m) (Syn.shift i))
        (colVec (Syn.shift W) (Syn.shift m)
          (inst2 F (var 0) (pairT (Syn.shift i) (Syn.shift z)))) (Syn.shift m) one)

/-- At column i, the positions are F(g, (i,z)) for g below N. -/
def freeColumns (F : PTm 2) (W m k N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    copiesAt F (Syn.shift W) (Syn.shift m) (Syn.shift k) (Syn.shift N) (Syn.shift z) (var 0))

ipra_subst copiesAt [subst_boundedInto,subst_boundedInjective,subst_pairT,
  Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_colVec,subst_inst2]
ipra_subst freeColumns [subst_copiesAt,Syn.shift_subst,Syn.subst_shift]

theorem freeColumns.atColumn (h : Γ ⊢[PRAAx] freeColumns F W m k N z)
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] copiesAt F W m k N z i := by
  ipra_elim h at i with [hi] using [freeColumns,subst_copiesAt]

theorem copiesAt.column (h : Γ ⊢[PRAAx] copiesAt F W m k N z i) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] matEq (colVec W m i) (colVec W m (inst2 F a (pairT i z))) m one := by
  have t := h.andE₂.andE₂
  ipra_elim t at a with [ha] using [subst_matEq,subst_colVec,subst_inst2]

private def position (F : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  let idx := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  inst2 F (rem (var 0) N) (pairT (cell idx zero (quo (var 0) N)) z)

private def params (G W m k N z : PTm n) := pairT N (pairT (absorbIdx G zero W m zero k) z)

ipra_subst params [subst_pairT,subst_absorbIdx]

private theorem position_at (F : PTm 2) (G W m k N z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (position F) a (params G W m k N z) ≐
      inst2 F (rem a N) (pairT (pickedColumn G W m k (quo a N)) z) := by
  ipra_eval! [position,params,pickedColumn,subst_inst2,subst_pairT,subst_cell,quo,rem]

private theorem position_lt (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] freeColumns F W m k N z)
    (ha : Γ ⊢[PRAAx] lt a (N*selectedRank G W m k)) :
    Γ ⊢[PRAAx] lt (inst2 (position F) a (params G W m k N z)) k := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ha))
  have sel := picked_column gs gp (Division.quo_lt_of_lt_mul pos ha)
  have c := freeColumns.atColumn h sel.andE₁
  exact lt_congr (position_at _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (bounded_into_at F _ _ _ _ c.andE₁ (div_mod_at pos).andE₂)

private theorem position_unique (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] freeColumns F W m k N z)
    (ha : Γ ⊢[PRAAx] lt a (N*selectedRank G W m k))
    (hb : Γ ⊢[PRAAx] lt b (N*selectedRank G W m k))
    (eq : Γ ⊢[PRAAx] inst2 (position F) a (params G W m k N z) ≐
      inst2 (position F) b (params G W m k N z)) :
    Γ ⊢[PRAAx] a ≐ b := by
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_left (le_trans (Common.one_le_succ _) ha))
  have da := div_mod_at (x := a) pos
  have db := div_mod_at (x := b) pos
  have qa := Division.quo_lt_of_lt_mul pos ha
  have qb := Division.quo_lt_of_lt_mul pos hb
  have ca := freeColumns.atColumn h (picked_column gs gp qa).andE₁
  have cb := freeColumns.atColumn h (picked_column gs gp qb).andE₁
  ipra_rw [position_at,position_at] at eq
  have same := copiesAt.column ca da.andE₂
  ipra_rw [eq] at same using [subst_matEq,subst_colVec]
  have q := picked_column_unique gs gp qa qb
    (matEq_trans same (matEq_symm (copiesAt.column cb db.andE₂)))
  ipra_rw [q] at eq using [subst_inst2,subst_pairT,subst_pickedColumn]
  have r := bounded_injective_at F _ _ _ _ cb.andE₂.andE₁ da.andE₂ db.andE₂ eq
  exact da.andE₁.eqTrans ((congrAdd (congrMul (.eqRefl _) q) r).eqTrans db.andE₁.eqSymm)

theorem rank_of_free_columns (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] freeColumns F W m k N z) :
    Γ ⊢[PRAAx] le (selectedRank G W m k*N) k := by
  ipra_rw [mul_comm (selectedRank G W m k) N]
  refine bounded_injection_le (position F) _ _ (params G W m k N z) ?_ ?_
  · unfold boundedInto
    ipra_enter [ha] with [gs,gp,h] using [subst_symmetric,subst_positivePivots,
      subst_freeColumns,selectedRank,subst_absorbRank,subst_params,subst_inst2]
    exact position_lt gs gp h ha
  · unfold boundedInjective distinctRow
    ipra_enter [ha,hb,eq] with [gs,gp,h] using [subst_symmetric,subst_positivePivots,
      subst_freeColumns,selectedRank,subst_absorbRank,subst_params,subst_inst2]
    exact position_unique gs gp h ha hb eq

theorem freeColumns.rank_le (h : Γ ⊢[PRAAx] freeColumns F W m k N z) :
    Γ ⊢[PRAAx] le (selectedRank (identityMat m) W m k*N) k :=
  rank_of_free_columns (sym m) (pivots m) h

#print axioms freeColumns.atColumn
#print axioms copiesAt.column
#print axioms rank_of_free_columns
#print axioms freeColumns.rank_le

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
