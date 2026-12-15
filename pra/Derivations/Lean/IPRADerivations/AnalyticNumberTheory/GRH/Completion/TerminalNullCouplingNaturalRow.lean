import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePlanResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullAccuracyCross
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingNaturalWeight

/-! Express the cleared coefficient as a linear sum over the bounded natural source scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume degreeWord subst_degreeWord)
open TerminalFillingKronecker (labelRange subst_labelRange)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode_congr)
open GaussianRationalFubini (rowBody row_body_at row_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace SourcePlan

variable (s : SourcePlan) (a : FamilyNetwork 1)

def factors (p D d : PTm 1) : PTm 2 :=
  naturalWeight (Syn.shift p) (Syn.shift D) (Syn.shift d) s.length * s.scalar

/-- The entry at a label and term is the weight times the candidate
scalar times the number of occurrences of the label. -/
def matrix (b D d : PTm 1) : PTm 3 :=
  inst2 (s.factors a.p D d) (var 1) (var 2) * frequencies (s.words a b d)

def rowSum (b D d j : PTm 1) :=
  ap2 (sumF (rowBody (s.matrix a b D d))) s.size (pairT j (var 0))

theorem matrix_at (b D d : PTm 1) (j t x : PTm n) :
    inst3 (s.matrix a b D d) j t x =
      inst2 (s.factors a.p D d) t x * inst3 (frequencies (s.words a b d)) j t x := by
  simp only [matrix,inst3,PTm.subst_mul,subst_inst2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem row_agreement {Δ : List (Fm PTm 1)} (b D d j : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hD : Δ ⊢[PRAAx] le one D)
    (ok : Δ ⊢[PRAAx] s.natural.fits a b d) :
    Δ ⊢[PRAAx] agreesAt a.p d
      (multiply (natCode (pw a.p d)) (inst2 ((s.natural.terms a b d).series a.p D d) j (var 0)))
      (natCode (s.rowSum a b D d j)) := by
  unfold SourceTerms.series
  rw [LiftDual.sum_source_at,slot_inst]
  refine scaled_natural_sum _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [ht] with [hp,hD] using [subst_prime,subst_pairT,pw]
  have valid := ok.allOpen.wk.impE ht
  have room := le_trans (le_add_right _ _) (le_congr (.eqRefl _) valid.andE₂.andE₂.andE₁ (le_refl _))
  have len := coupling_length_double _ _ _ _ _ hp room
  rw [← row_body_at,← row_body_at]
  refine agree_congr (multiply_congr (.eqRefl _) (row_entry _ _ _ _).eqSymm)
    (natCode_congr (row_entry _ _ _ _).eqSymm) ?_
  have index (f : PTm 2) : inst2 f (var 0 : PTm 2) (var 1) = f := by
    simpa only [Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using source_index f
  rw [source_matrix_at,matrix_at,index,index]
  exact natural_weight _ _ _ _ _ _ hp hD len

end SourcePlan

#print axioms SourcePlan.matrix_at
#print axioms SourcePlan.row_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
