import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingTransfer

/-! Reduce a pairing of an approximated source jet to a finite family of natural contractions, each scaled by its own scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_add)
open RationalAlgebra (multiply_add multiply_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open MinorSubst (degreeWord)
open LiftDual (pairing sumSource pairing_integral_of_approximation pairing_fubini)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_integral_of_contractions (d U i T : PTm 1) (G c : PTm 2) (R B : PTm 3)
    (J p x l h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (approximation : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      degreeWord (inst1 d (Syn.shift x)) (inst1 U (Syn.shift x)) (var 0) (inst1 d (Syn.shift x)) ⟶
      agreesAt (Syn.shift p) zero (inst2 G (var 0) (Syn.shift x))
        (inst2 (sumSource (sourceMatrix R c) T) (var 0) (Syn.shift x))))
    (paid : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 T x)) ⟶
      integral (Syn.shift p) (multiply (Syn.shift (natCode (pw p h)))
        (multiply (inst2 c (var 0) (Syn.shift x)) (natCode
          (contraction d U i R B (Syn.shift J) (var 0) (Syn.shift x) (Syn.shift l))))))) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p h)) (LiftDual.pairing d U i G B J x l)) := by
  let M := sourceMatrix R c
  let V := LiftDual.pairedMatrix d U i M B
  refine pairing_integral_of_approximation d U i G (sumSource M T) B J p x l h hp approximation ?_
  refine integral_congr p (multiply_congr (.eqRefl (natCode (pw p h)))
    (pairing_fubini d U i M B T J x l)) ?_
  refine scaled_sum_integral (RationalFiniteFubini.columnSumBody V) p h (inst1 T x)
    (pairT J (pairT x l)) hp ?_
  ipra_enter [ht] using [subst_pairT]
  ipra_scope t sh Δ shifting [J,x,l]
  have step := paid.allOpen
  simp only [Syn.shift,subst_inst1,subst_natCode,pw,subst_ap2] at step
  have hs := step.wk.impE ht
  have hc := (RationalFiniteFubini.column_sum_at (Γ := Δ) V t J' (pairT x' l')).eqTrans
    (paired_column d U i R B c J' t x' l')
  exact integral_congr _ (multiply_congr (.eqRefl _) hc) hs

#print axioms pairing_integral_of_contractions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
