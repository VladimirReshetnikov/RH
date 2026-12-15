import IPRADerivations.Algebra.FiniteSeries.RationalProductRows
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRotation
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.RationalTableRows

/-! # Cyclic phases permute whole rows of a prefactor matrix

At phase zero the table contains the normalized input coordinates.
At any other phase the row codes agree exactly after reindexing. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table_rows_equal)
open LeanProofs.IPRA.Analysis.RationalArithmetic (recode)
open private productCell from IPRADerivations.Algebra.FiniteSeries.RationalProductRows

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem phase_cell_at (m N k Y j i : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j m) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (entry (phaseRows m N k Y) (rem (k+j) m)) i ≐ recode (entry (entry Y i) j) :=
  (product_rows_at (cyclicTensor m) m N (rationalBasis m k) Y _ i (rotation_index m k j hj) hi).eqTrans
    (cyclic_basis_rotation m k _ j hk hj)

theorem phase_zero_at (m N Y j i : PTm n) (hj : Γ ⊢[PRAAx] lt j m) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (entry (phaseRows m N zero Y) j) i ≐ recode (entry (entry Y i) j) := by
  have h := le_trans (Common.one_le_succ j) hj
  have e := (congrAp2 remF (zero_add j) (.eqRefl m)).eqTrans
    (Division.div_mod_of_lt (Common.pos_of_one_le h) hj).andE₂
  exact (entry_congr (entry_congr (.eqRefl _) e.eqSymm) (.eqRefl _)).eqTrans
    (phase_cell_at m N zero Y j i h hj hi)

theorem phase_rows_rotate (m N k Y j : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (phaseRows m N k Y) (rem (k+j) m) ≐ entry (phaseRows m N zero Y) j := by
  have cells : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      entry (Syn.shift (entry (phaseRows m N k Y) (rem (k+j) m))) (var 0) ≐
      entry (Syn.shift (entry (phaseRows m N zero Y) j)) (var 0)) := by
    ipra_enter [hi] with [hk,hj] using [subst_entry,subst_phaseRows,rem,subst_ap2]
    exact (phase_cell_at _ _ _ _ _ _ hk hj hi).eqTrans (phase_zero_at _ _ _ _ _ hj hi).eqSymm
  let data := fun a => pairT (pairT (cyclicTensor m) m) (pairT (rationalBasis m a) Y)
  exact table_rows_equal productCell productCell m m N (data k) (data zero) _ j
    (rotation_index m k j hj) hj cells

#print axioms phase_zero_at
#print axioms phase_rows_rotate

end LeanProofs.IPRA.Algebra.FiniteSeries
