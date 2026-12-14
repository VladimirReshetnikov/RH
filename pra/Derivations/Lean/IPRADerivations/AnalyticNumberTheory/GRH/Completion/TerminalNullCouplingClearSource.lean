import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingClearScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceTerms

/-! The source approximation can be tested at the single precision d after
clearing both sides by p^d. All entries of the cleared expansion are integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.SourceTerms

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (degreeWord volume)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalDeterminantPrimeIntegral (integral integral_multiply)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {Γ : List (Fm PTm 1)} (s : SourceTerms) (a : FamilyNetwork 1)

def clearedRepresents (b D d J : PTm 1) (G : PTm 2) :=
  let U := volume a.Q b a.m
  let x := Syn.shift (var 0 : PTm 1)
  let c := natCode (pw (Syn.shift a.p) (Syn.shift d))
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    degreeWord (inst1 d x) (inst1 U x) (var 0) (inst1 d x) ⟶
    agreesAt (Syn.shift a.p) (Syn.shift d) (multiply c (inst2 G (var 0) x))
      (multiply c (inst2 (s.series a.p D d) (var 0) x)))

theorem represents_of_cleared (b D d J : PTm 1) (G : PTm 2) (hp : Γ ⊢[PRAAx] prime a.p)
    (e : Γ ⊢[PRAAx] s.clearedRepresents a b D d J G) :
    Γ ⊢[PRAAx] s.represents a b D d J G := by
  ipra_enter [hj,word] with [hp] using [subst_prime]
  exact clear_agreement _ _ _ _ hp ((e.allOpen.wk.wk.impE hj).impE word)

theorem cleared_of_represents (b D d J : PTm 1) (G : PTm 2) (hp : Γ ⊢[PRAAx] prime a.p)
    (e : Γ ⊢[PRAAx] s.represents a b D d J G) :
    Γ ⊢[PRAAx] s.clearedRepresents a b D d J G := by
  ipra_enter [hj,word] with [hp] using [subst_prime]
  exact cleared_of_agreement _ _ _ _ hp ((e.allOpen.wk.wk.impE hj).impE word)

theorem cleared_series_integral (b D d j : PTm 1) (hp : Γ ⊢[PRAAx] prime a.p)
    (hD : Γ ⊢[PRAAx] le one D) (ok : Γ ⊢[PRAAx] s.admissible a b d) :
    Γ ⊢[PRAAx] integral a.p (multiply (natCode (pw a.p d)) (inst2 (s.series a.p D d) j (var 0))) := by
  unfold series
  rw [LiftDual.sum_source_at,slot_inst]
  refine scaled_sum_integral _ _ _ _ _ hp ?_
  ipra_enter [ht] with [hp,hD] using [subst_prime,subst_natCode,pw,subst_pairT]
  have valid := ok.allOpen.wk.impE ht
  have room := le_trans (le_add_right _ _) valid.andE₂.andE₂.andE₁
  have len := coupling_length_double _ _ _ _ _ hp room
  have paid := unit_scale_degree _ _ _ _ _ hp hD len valid.andE₂.andE₁
  rw [← GaussianRationalFubini.row_body_at]
  refine integral_congr _ (multiply_congr (.eqRefl _) (GaussianRationalFubini.row_entry _ _ _ _)) ?_
  have index := source_index (s.weights a.p D d)
  simp only [Syn.shift,Syn.subst_var,show Fin.succ (0 : Fin 1) = 1 from rfl] at index
  rw [source_matrix_at,index]
  exact integral_congr _ (multiply_associative _ _ _).eqSymm
    (integral_multiply _ _ _ hp paid (VectorJet.nat_integral _ _ hp))

#print axioms represents_of_cleared
#print axioms cleared_of_represents
#print axioms cleared_series_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.SourceTerms
