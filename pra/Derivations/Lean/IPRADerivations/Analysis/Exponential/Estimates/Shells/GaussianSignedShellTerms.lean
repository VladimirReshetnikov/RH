import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianShellAmplitude
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianDiagonalCharacter

/-! # Sign selection from the exact Gaussian samples

First compute the word from the flattened amplitudes. Then use that
same word at every radius, including those beyond the selection table.
The weight is computed only after the amplitude clocks have been fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianSignedShell

open_ipra

open LeanProofs.IPRA.Foundations.VariableBlocks (index start)
open GaussianBinaryAverage (selected selected_lt signWeight signWeight_bound signedTable signedData
  signed_entry)
open GaussianRationalConjugation (point_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def choice (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (x : PTm n) :=
  selected B (flat len A f t) (size len x) x

def coefficient (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (r j x : PTm n) :=
  signWeight B (size len x) (choice B len A f t x) (index len r j x) x

def weight (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) : PTm 2 :=
  coefficient B len A f t (fstT (var 1)) (var 0) (sndT (var 1))

def target (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) := signedTable B (flat len A f t)
def targetData (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (x : PTm n) :=
  signedData (size len x) (choice B len A f t x) x
ipra_subst [choice,coefficient,targetData]

theorem choice_lt (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] lt (choice B len A f t x) (pw two (size len x)) := selected_lt _ _ _ _

theorem weight_at (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (r j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weight B len A f t) j (pairT r x) ≐ coefficient B len A f t r j x := by
  simp only [inst2,weight,subst_coefficient,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (coefficient B len A f t (var 0) (var 1) (var 2) : PTm 3) with
    [fst_pair r x,.eqRefl j,snd_pair r x]

theorem weight_bound (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (r j x : PTm n) :
    Γ ⊢[PRAAx] bounded (inst2 (weight B len A f t) j (pairT r x)) one one :=
  bound_congr (weight_at B len A f t r j x).eqSymm (.eqRefl _) (.eqRefl _)
    (signWeight_bound _ _ _ _ _)

theorem term_eq (B : PTm 3) (len A : PTm 2) (f : PR 2) (t : PTm 2) (r j x : PTm n)
    (hr : Γ ⊢[PRAAx] lt r (count x)) (hj : Γ ⊢[PRAAx] lt j (inst2 len r x)) :
    Γ ⊢[PRAAx] inst2 (terms A (weight B len A f t) f t) j (args len r x) ≐
      inst2 (target B len A f t) (index len r j x) (targetData B len A f t x) := by
  have e := flat_at len A f t r j x hr hj
  exact (term_at len A _ f t r j x).eqTrans
    ((qmul_congr (qmul_congr (point_congr e.eqSymm) e.eqSymm)
      (weight_at B len A f t r j x)).eqTrans
        (signed_entry B _ (size len x) (choice B len A f t x) _ _).eqSymm)

#print axioms choice_lt
#print axioms weight_at
#print axioms weight_bound
#print axioms term_eq

end LeanProofs.IPRA.Analysis.GaussianSignedShell
