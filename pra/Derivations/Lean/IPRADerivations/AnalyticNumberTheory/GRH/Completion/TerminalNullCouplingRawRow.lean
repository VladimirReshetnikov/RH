import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRootEntry

/-! Recover the entire corrected sum from the uncorrected exponential numerator at precision 2d. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalFubini (rowBody row_body_at row_entry)
open TerminalJetResidueProducts (rem_sum_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

/-- A projected numerator before removing the rounded prime power. -/
def splits (p D d : PTm 1) (Z : PTm 2) :=
  let q := pw (Syn.shift p) (Syn.shift d + Syn.shift d)
  let k := rootOrder (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length
  Fm.all (lt (var 0) (Syn.shift s.size) ⟶ rem Z q ≐ rem (pw (Syn.shift p) k * s.scalar) q)

def rawFactors (p d : PTm 1) (Z : PTm 2) : PTm 2 :=
  expWeight (Syn.shift p) (Syn.shift d) s.length * Z

def rawMatrix (b d : PTm 1) (Z : PTm 2) : PTm 3 :=
  inst2 (s.rawFactors a.p d Z) (var 1) (var 2) * frequencies (s.words a b d)

def rawSum (b d j : PTm 1) (Z : PTm 2) :=
  ap2 (sumF (rowBody (s.rawMatrix a b d Z))) s.size (pairT j (var 0))

theorem raw_matrix_at (b d : PTm 1) (Z : PTm 2) (j t x : PTm n) :
    inst3 (s.rawMatrix a b d Z) j t x =
      inst2 (s.rawFactors a.p d Z) t x * inst3 (frequencies (s.words a b d)) j t x := by
  simp only [rawMatrix,inst3,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem raw_row {Δ : List (Fm PTm 1)} (b D d j : PTm 1) (Z : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (hD : Δ ⊢[PRAAx] le one D)
    (ok : Δ ⊢[PRAAx] s.natural.fits a b d) (split : Δ ⊢[PRAAx] s.splits a.p D d Z) :
    Δ ⊢[PRAAx] rem (s.rawSum a b d j Z) (pw a.p (d+d)) ≐
      rem (pw a.p d * s.rowSum a b D d j) (pw a.p (d+d)) := by
  refine rem_sum_factor _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) ?_
  ipra_enter [ht] with [hp,hD] using [subst_prime,subst_pairT,pw]
  have valid := ok.allOpen.wk.impE ht
  have room := le_trans (le_add_right _ _) (le_congr (.eqRefl _) valid.andE₂.andE₂.andE₁ (le_refl _))
  have len := coupling_length_double _ _ _ _ _ hp room
  rw [← row_body_at,← row_body_at]
  refine (congrAp2 remF (row_entry _ _ _ _) (.eqRefl _)).eqTrans (Prf.eqTrans ?_
    (congrAp2 remF (congrMul (.eqRefl _) (row_entry _ _ _ _).eqSymm) (.eqRefl _)))
  have index (f : PTm 2) : inst2 f (var 0 : PTm 2) (var 1) = f := by
    simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using source_index f
  rw [raw_matrix_at,matrix_at,index,index]
  exact root_entry _ _ _ _ _ _ _ hp hD len (split.allOpen.wk.impE ht)

end SourcePlan

#print axioms SourcePlan.raw_matrix_at
#print axioms SourcePlan.raw_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
