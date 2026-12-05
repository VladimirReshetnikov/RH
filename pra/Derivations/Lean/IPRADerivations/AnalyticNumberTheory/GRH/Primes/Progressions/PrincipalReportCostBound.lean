import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalNonzeroCorrectionLower
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison

/-! Polynomial bounds for the explicit pole-corrected head and stored
principal evaluation costs. All input magnitudes and fixed arithmetic
parameters are charged to a common base. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalReportCostBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open QuarticTaylorCoefficientProgram (anchor)
open PrincipalNonzeroOrdinateUpper (box ambient compactCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem numeral_add (a b : ℕ) : Γ ⊢[PRAAx] num a+num b ≐ num (a+b) := by
  induction b with
  | zero => exact add_zero _
  | succ b ih => exact (add_succ _ _).eqTrans (congrSucc ih)

private theorem numeral_le {a b : ℕ} (h : a ≤ b) : Γ ⊢[PRAAx] le (num a) (num b) := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_succ_self _)

/-- A dyadic coefficient and a polynomial degree, both fixed natural
numbers, bound this actual object term. -/
abbrev Fits (Γ : List (Fm PTm n)) (V x : PTm n) (c e : ℕ) :=
  Γ ⊢[PRAAx] le x (unit (num c)*pw V (num e))

theorem base {V x : PTm n} (h : Γ ⊢[PRAAx] le x V) : Fits Γ V x 0 1 :=
  le_congr (.eqRefl _) ((congrMul (pw_zero two) (pw_one V)).eqTrans (one_mul V)).eqSymm h

theorem raise {V x : PTm n} {c d a b : ℕ} (hV : Γ ⊢[PRAAx] le one V)
    (hc : c ≤ d) (he : a ≤ b) (h : Fits Γ V x c a) : Fits Γ V x d b :=
  le_trans h (Common.mul_le_mul (pw_le_pw_exp Common.one_le_two (numeral_le hc))
    (pw_le_pw_exp hV (numeral_le he)))

theorem product {V x y : PTm n} {c d a b : ℕ} (h : Fits Γ V x c a) (k : Fits Γ V y d b) :
    Fits Γ V (x*y) (c+d) (a+b) := by
  have u : Γ ⊢[PRAAx] unit (num c)*unit (num d) ≐ unit (num (c+d)) :=
    (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (numeral_add c d) (.eqRefl _))
  have v : Γ ⊢[PRAAx] pw V (num a)*pw V (num b) ≐ pw V (num (a+b)) :=
    (pw_add V _ _).eqSymm.eqTrans (congrAp2 powF (numeral_add a b) (.eqRefl _))
  exact le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx]
    unit (num c)*pw V (num a)*(unit (num d)*pw V (num b)) ≐
      (unit (num c)*unit (num d))*(pw V (num a)*pw V (num b))).eqTrans (congrMul u v))
    (Common.mul_le_mul h k)

theorem sum {V x y : PTm n} {c d a b : ℕ} (hV : Γ ⊢[PRAAx] le one V)
    (h : Fits Γ V x c a) (k : Fits Γ V y d b) : Fits Γ V (x+y) (max c d+1) (max a b) := by
  let C := num (max c d) (n := n)
  let E := num (max a b) (n := n)
  let T := unit C*pw V E
  have hx := raise hV (Nat.le_max_left c d) (Nat.le_max_left a b) h
  have hy := raise hV (Nat.le_max_right c d) (Nat.le_max_right a b) k
  have joined : Γ ⊢[PRAAx] le (x+y) (T+T) := le_trans (add_le_add_right y hx) (add_le_add_left T hy)
  exact le_congr (.eqRefl _) ((by dsimp only [T]; ipra_ring : Γ ⊢[PRAAx]
    T+T ≐ (unit C*two)*pw V E).eqTrans (congrMul (pw_succ two C).eqSymm (.eqRefl _))) joined

theorem dyadic (V : PTm n) (b : ℕ) : Fits Γ V (unit (num b)) b 0 :=
  le_congr (.eqRefl _) ((congrMul (.eqRefl _) (pw_zero V)).eqTrans (Common.mul_one_right _)).eqSymm (le_refl _)

theorem digit (V : PTm n) (a b : ℕ) (h : a ≤ 2^b) : Fits Γ V (num a) b 0 :=
  le_trans (le_congr (.eqRefl _) (pw_numeral 2 b).eqSymm (numeral_le h)) (dyadic V b)

theorem power {V x : PTm n} {c e : ℕ} (k : ℕ) (hx : Fits Γ V x c e) :
    Fits Γ V (pw x (num k)) (c*k) (e*k) := by
  induction k with
  | zero =>
    exact le_congr (pw_zero x).eqSymm ((congrMul (pw_zero two) (pw_zero V)).eqTrans (one_mul one)).eqSymm (le_refl _)
  | succ k ih => exact le_congr (pw_succ x _).eqSymm (.eqRefl _) (product ih hx)

private theorem cutoff_cost (q A V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hA : Γ ⊢[PRAAx] le A V) :
    Fits Γ V (PrincipalTaylorCommonCutoff.cutoffCost q A) 18 3 := by
  have k := digit (Γ := Γ) V
  have twoQ := product (k 2 1 (by decide)) (product (base hq) (k 2 1 (by decide)))
  have C := sum h (product twoQ (product (k 514 10 (by decide)) (base hA))) twoQ
  have x := product (sum h (base hA) (base hA)) C
  have y := sum h (product (product (k 1028 11 (by decide)) (base hA)) (base hA))
    (product (k 4 2 (by decide)) (base hA))
  exact raise h (by decide) (by decide) (sum h x y)

private theorem coefficients (q J V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hA : Γ ⊢[PRAAx] le (anchor J) V) :
    Fits Γ V (PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap q J) 18 3 := by
  let A := anchor J
  have k := digit (Γ := Γ) V
  have hA' := base hA
  have mA := base (le_trans (Common.monus_le_self A one) hA)
  have width : Fits Γ V (NonprincipalOuterGainDyadicRate.blockWidth 3) 4 0 :=
    le_congr (by change Γ ⊢[PRAAx] num 9 ≐ succ (two*succ (num 3)); ipra_ring)
      (.eqRefl _) (k 9 4 (by decide))
  have twoQ := product (k 2 1 (by decide)) (product (base hq) (k 2 1 (by decide)))
  have C := sum h (product twoQ (product (k 18 5 (by decide)) hA')) twoQ
  have x := product (sum h hA' hA') C
  have y := sum h (product (product (product (k 4 2 (by decide)) width) hA') hA')
    (product (k 4 2 (by decide)) hA')
  have adjustment := sum h (sum h mA hA') (k 1 0 (by decide))
  exact raise h (by decide) (by decide)
    (sum h (k 5 3 (by decide)) (sum h (sum h x y) adjustment))

private theorem tail_cost (q R C B V d : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hR : Γ ⊢[PRAAx] le R V) (hC : Γ ⊢[PRAAx] le C V)
    (hB : Γ ⊢[PRAAx] le B V) (hu : Fits Γ V (unit d) 32 0) :
    Fits Γ V (PrincipalRegularizedCofinalTail.cost q R C B d) 52 4 := by
  have k := digit (Γ := Γ) V
  have B' := base hB
  have ratio := sum h (sum h (product (k 100 7 (by decide)) (product B' B')) (product (k 9 4 (by decide)) B'))
    (k 10 4 (by decide))
  have defect := sum h (product (k 3 2 (by decide)) ratio) (k 1 0 (by decide))
  have width := product (le_trans (le_congr (.eqRefl _) (Common.pos_of_one_le (GaussianCoefficientNameBounds.unit_positive d)).eqSymm (le_succ_self _)) hu) (base hq)
  have osc := sum h (product (k 9 4 (by decide)) (base hR)) (k 2 1 (by decide))
  have main := product (base hC) (product (product (k 2 1 (by decide)) (product (base hq) (k 2 1 (by decide))))
    (sum h (k 3 2 (by decide)) (product width osc)))
  exact raise h (by decide) (by decide) (sum h main (product width defect))

private theorem residual_cost (q C B V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hC : Γ ⊢[PRAAx] le C V) (hB : Γ ⊢[PRAAx] le B V) :
    Fits Γ V (PrincipalRawResidualBand.cost q C B) 18 4 := by
  have k := digit (Γ := Γ) V
  have B' := base hB
  have ratio := sum h (sum h (product (k 100 7 (by decide)) (product B' B')) (product (k 9 4 (by decide)) B'))
    (k 10 4 (by decide))
  have defect := sum h (product (k 3 2 (by decide)) ratio) (k 1 0 (by decide))
  exact raise h (by decide) (by decide) (sum h (product (base hC) (product (base hq) (k 6 3 (by decide)))) (product (base hq) defect))

/-- The literal d=32 cofinal cutoff, clock and Abel tail costs together
are bounded by a fixed-degree polynomial in the common input bound. -/
theorem raw (q R C B A V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hR : Γ ⊢[PRAAx] le R V) (hC : Γ ⊢[PRAAx] le C V)
    (hB : Γ ⊢[PRAAx] le B V) (hA : Γ ⊢[PRAAx] le A V) :
    Fits Γ V (PrincipalTaylorRawTerminalAgreement.cost q R C B A) 64 4 := by
  have k := digit (Γ := Γ) V
  have mA := base (le_trans (Common.monus_le_self A one) hA)
  have sumA := sum h (sum h mA (base hA)) (k 1 0 (by decide))
  have head := sum h (product (k 3 2 (by decide)) (tail_cost q R C B V _ h hq hR hC hB (dyadic V 32)))
    (residual_cost q C B V h hq hC hB)
  have clock := product sumA (k 4 2 (by decide))
  have re := sum h (sum h (product mA (k 2 1 (by decide))) (k 2 1 (by decide))) (k 2 1 (by decide))
  have compare := sum h (product sumA (k 15 4 (by decide))) (sum h (cutoff_cost q A V h hq hA) (sum h re (k 1 0 (by decide))))
  exact raise h (by decide) (by decide) (sum h head (sum h clock compare))

private theorem outer_radius (J V : PTm n) (h : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le (anchor J) V) :
    Fits Γ V (PrincipalRightUniformDerivative.outerNumerator J) 4 1 := by
  let A := anchor J
  have k := digit (Γ := Γ) V
  have a8 := product (k 8 3 (by decide)) (base hA)
  have small := le_trans (Common.monus_le_self (num 8*A) (num 3)) a8
  exact
    le_congr (by dsimp only [PrincipalRightUniformDerivative.outerNumerator,PrincipalRightUniformDerivative.innerNumerator,A]; ipra_ring)
      (.eqRefl _) (sum h small (k 1 0 (by decide)))

/-- Uniform variation of the actual pole-corrected principal
polynomials at any scheduled stage is bounded by degree six. -/
theorem variation (q J V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hA : Γ ⊢[PRAAx] le (anchor J) V) :
    Fits Γ V (PrincipalRightUniformDerivative.valueCap q J) 31 6 := by
  have o := outer_radius J V h hA
  have deriv := product (product (coefficients q J V h hq hA) o) o
  exact sum h (product deriv o) deriv

/-- Explicit coefficient of the original prescribed-stage cofinal
comparison, independently of the adaptive raw evaluation clocks. -/
theorem prescribed (q J V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hA : Γ ⊢[PRAAx] le (anchor J) V)
    (hC : Γ ⊢[PRAAx] le (monus (anchor J) one+anchor J) V) :
    Fits Γ V (PrincipalPrescribedCofinalComparison.cost q J) 55 4 := by
  let A := anchor J
  have k := digit (Γ := Γ) V
  have cap := tail_cost q A _ A V two h hq hA hC hA
    (raise h (by decide : 2 ≤ 32) (by decide) (dyadic V 2))
  have a := sum h (sum h (base (le_trans (Common.monus_le_self A one) hA)) (base hA)) (k 1 0 (by decide))
  exact raise h (by decide) (by decide) (sum h (product (k 2 1 (by decide)) cap)
    (sum h (product a (k 4 2 (by decide))) (k 7 3 (by decide))))

/-- The corrected head cap includes the actual d=32 tail comparison
and the explicit quarter-table coefficient norm. -/
theorem compact (q J H V : PTm n) (h : Γ ⊢[PRAAx] le one V)
    (hq : Γ ⊢[PRAAx] le q V) (hR : Γ ⊢[PRAAx] le (ambient H) V)
    (hC : Γ ⊢[PRAAx] le (monus (anchor J) one+anchor J) V) (hB : Γ ⊢[PRAAx] le (box H) V)
    (hA : Γ ⊢[PRAAx] le (anchor J) V) :
    Fits Γ V (compactCap q J H) 66 4 := by
  have outer := outer_radius J V h hA
  have cap := product (coefficients q J V h hq hA) outer
  exact raise h (by decide) (by decide) (sum h (raw q _ _ _ _ V h hq hR hC hB hA) cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalReportCostBound
