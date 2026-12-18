import IPRADerivations.Analysis.Polynomials.Products.RationalAddressScale

/-! # Local bounds for an addressed polynomial table

Each entry selects one coefficient list. The computed multiplier
clears every table in a finite family at once. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAddressScale (weight subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a L m U d h k i j : PTm n}

def tableRowBounds (p a L m U k i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    RationalWeightedLocal.coefficients (Syn.shift p) (Syn.shift a)
      (RationalAddressScale.read (Syn.shift L) (cell (Syn.shift U) (Syn.shift i) (var 0))) (Syn.shift m))

def tableBounds (p a L m U h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ tableRowBounds (Syn.shift p) (Syn.shift a)
    (Syn.shift L) (Syn.shift m) (Syn.shift U) (Syn.shift k) (var 0))

ipra_subst tableRowBounds [Syn.shift_subst,Syn.subst_shift,subst_cell,RationalAddressScale.subst_read,
  RationalWeightedLocal.subst_coefficients]
ipra_subst tableBounds [Syn.shift_subst,Syn.subst_shift,subst_tableRowBounds]

theorem tableBounds_at (src : Γ ⊢[PRAAx] tableBounds p a L m U h k)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p a (RationalAddressScale.read L (cell U i j)) m := by
  ipra_specialize src at i as row with [hi] using [tableBounds,subst_tableRowBounds]
  ipra_elim row at j with [hj] using [tableRowBounds,subst_cell,RationalAddressScale.subst_read,
    RationalWeightedLocal.subst_coefficients]

theorem paid_table (f : PTm 2) (L m y h k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] tableBounds p (weight f L m y p d h k) L m (inst2 f i y) h k := by
  unfold tableBounds tableRowBounds
  ipra_enter [ha,hb] with [hp,hi] using [subst_prime,subst_weight,subst_cell,
    RationalAddressScale.subst_read,RationalWeightedLocal.subst_coefficients]
  exact RationalAddressScale.paid f _ _ _ hp hi ha hb

#print axioms tableBounds_at
#print axioms paid_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

namespace LeanProofs.IPRA.Analysis.RationalAddressScale

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (tableRowBounds tableBounds subst_tableRowBounds subst_tableBounds tableBounds_at paid_table)

end LeanProofs.IPRA.Analysis.RationalAddressScale
