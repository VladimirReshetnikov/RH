import IPRADerivations.Algebra.FiniteFields.Words.MonicPowerAgreement
import IPRADerivations.Algebra.FiniteFields.Words.ScanMatrix

/-! # Projecting a matrix of weighted powers

At both moduli, column j contains the coefficients of B times
the j-th power of X reduced modulo the monic relation. The two
relations can be any pair with matching residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Algebra.PolynomialWords (primeWordAgreement subst_primeWordAgreement agreement_at)
open LeanProofs.IPRA.Foundations.ResidueWords (code_lt code_digit)
open private scanColumn scan_column from IPRADerivations.Algebra.FiniteFields.Words.ScanMatrix

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d J H X x B b L i j : PTm n}

theorem scan_matrix_lt_of_pos (d J X B L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (scanMatrix q d J X B L) (size q d L) :=
  code_lt _ _ _ (pw_one_le hq d)

theorem scan_matrix_column_of_bounds (X B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] column q d (scanMatrix q d J X B L) j ≐
      WordField.mul q d J B (WordField.power q d J X j) := by
  have live := pw_one_le (le_trans Common.one_le_two hq) d
  exact (code_digit scanColumn (pairT B (WordField.args q d J X)) live hj).eqTrans
    ((rem_of_eq (scan_column q d J X B j)).eqTrans
      (Division.div_mod_of_lt (Common.pos_of_one_le live) (monic_mul_lt _ _ hq hJ)).andE₂)

theorem scan_matrix_entry_of_bounds (X B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] entry q d (scanMatrix q d J X B L) i j ≐
      coef q (WordField.mul q d J B (WordField.power q d J X j)) i :=
  (entry_digit _ _ (le_trans Common.one_le_two hq) hi).eqTrans
    (coef_congr (.eqRefl _) (scan_matrix_column_of_bounds X B hq hJ hj) (.eqRefl _))

theorem scan_matrix_project (L : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] dvd p q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) (hH : Γ ⊢[PRAAx] lt H (pw p d))
    (hX : Γ ⊢[PRAAx] lt X (pw q d)) (hx : Γ ⊢[PRAAx] lt x (pw p d))
    (hB : Γ ⊢[PRAAx] lt B (pw q d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (rel : Γ ⊢[PRAAx] primeWordAgreement q p d J H)
    (ex : Γ ⊢[PRAAx] primeWordAgreement q p d X x)
    (eb : Γ ⊢[PRAAx] primeWordAgreement q p d B b) :
    Γ ⊢[PRAAx] changeBase q p d L (scanMatrix q d J X B L) ≐ scanMatrix p d H x b L := by
  have l := le_trans Common.one_le_two hp
  refine ext l (changeBase_lt _ _ _ _ l) (scan_matrix_lt_of_pos _ _ _ _ _ l) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hq,hp,hd,hv,hJ,hH,hX,hx,hB,hb,rel,ex,eb,l] using
    [subst_entry,subst_changeBase,subst_scanMatrix,subst_primeWordAgreement,dvd]
  have powers := monic_power_agreement (var 1) hq hp hd hv hJ hH hX hx rel ex
  have product := monic_mul_agreement (le_trans Common.one_le_two hq) l hv hB hb
    (monic_power_lt _ _ hq hd hJ) (monic_power_lt _ _ hp hd hH) rel eb powers
  exact (changeBase_at _ _ l hi hj).eqTrans
    ((rem_of_eq (scan_matrix_entry_of_bounds _ _ hq hJ hi hj)).eqTrans
      ((agreement_at _ _ _ _ _ _ product hi).eqTrans
        (scan_matrix_entry_of_bounds _ _ hp hH hi hj).eqSymm))

#print axioms scan_matrix_lt_of_pos
#print axioms scan_matrix_column_of_bounds
#print axioms scan_matrix_entry_of_bounds
#print axioms scan_matrix_project

end LeanProofs.IPRA.Algebra.FiniteFields
