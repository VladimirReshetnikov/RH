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

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d J H X x B b : PTm n}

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

#print axioms scan_matrix_project

end LeanProofs.IPRA.Algebra.FiniteFields
