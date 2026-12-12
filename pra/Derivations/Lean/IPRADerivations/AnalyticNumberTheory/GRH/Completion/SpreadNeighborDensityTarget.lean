import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborConductorLoss

/-! An integer target for the main term in the ordinary weighted
count. Rounding the positive fourth root up allows an additive
comparison against a singular series. A quarter can be spent on the
nontrivial conductors and a half on all other errors combined. The
comparison itself is an analytic input, separate from these rates. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open SpreadMassOrbit (mass)
open SpreadMassNeighbors (shellScale)
open SpreadNeighborShellSampling (density credit)
open SpreadNeighborRankWeights (Program)
open FinalLevelRationalCutoff (roundUp round_up_lower)
open FinalLevelPiBracket (numerator denominator precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def target (J D f i A B : PTm n) :=
  let g := f*succ i
  roundUp (D*pw (J*one*pw A g) (num 4))
    (pw (pw (fact i) f*pw B g) (num 4)*pw D (two*succ i)) (num 4)

def mainTerm (A : Program) (p i f x D a : PTm n) :=
  let y := pairT (succ i) x
  target (mass A.weights (inst1 A.counts y) y*shellScale p i f)
    D f i (numerator (precision a)) (denominator (precision a))

def weighted (A : Program) (Q : PTm 2) (i x : PTm n) :=
  let y := pairT (succ i) x
  mass (credit A.weights Q) (inst1 A.counts y) y

theorem lower_of_target (C J D f i A B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (target J D f i A B) (num 4*C)) :
    Γ ⊢[PRAAx] SpreadMassFormula.lower (two*C) J D f i one two A B := by
  let g := f*succ i
  let V := pw (pw (fact i) f*pw B g) (num 4)*pw D (two*succ i)
  have hv : Γ ⊢[PRAAx] le one V := Common.one_le_mul _ _
    (pw_one_le (Common.one_le_mul _ _ (pw_one_le (Common.one_le_of_pos (fact_pos i)) _)
      (pw_one_le hb _)) _) (pw_one_le hd _)
  unfold SpreadMassFormula.lower
  refine le_trans (round_up_lower _ V (num 4) hv (by ipra_le!)) ?_
  unfold target at h
  exact le_congr (.eqRefl _) (by unfold V g; ipra_pow_eq)
    (mul_le_mul_left V (pw_le_pw (num 4) h))

theorem sufficient (C U H S : PTm n)
    (hh : Γ ⊢[PRAAx] le one H) (loss : Γ ⊢[PRAAx] le (num 4*S) H)
    (comparison : Γ ⊢[PRAAx] le (two*(U*H)) (two*(C*H)+two*(U*S)+U*H)) :
    Γ ⊢[PRAAx] le U (num 4*C) := by
  apply Common.mul_cancel_le hh
  ipra_le 2*sl comparison + 𝔞 U*sl loss

theorem density_of_series (A : Program) (Q L : PTm 2) (p i f x D a K H y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hh : Γ ⊢[PRAAx] le one H)
    (localBounds : Γ ⊢[PRAAx] bounds L f K H y)
    (comparison : Γ ⊢[PRAAx] let U := mainTerm A p i f x D a
      le (two*(U*H)) (two*(weighted A Q i x*H)+two*(U*total L f K y)+U*H)) :
    Γ ⊢[PRAAx] density A Q p i f x D a := by
  have hb := (FinalLevelPiBracket.size_bounds _ (FinalLevelPiBracket.precision_positive (Γ := Γ) a)).andE₁
  exact lower_of_target _ _ _ _ _ _ _ hd hb
    (sufficient _ _ _ _ hh (quarter L f K H y localBounds) comparison)

#print axioms density_of_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries
