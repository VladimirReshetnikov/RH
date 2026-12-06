import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Foundations.BoundedReflection

/-! # Integral Gaussian-rational coefficients and their bounded row test -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalIntegralRows

open_ipra
open GaussianRationalHorner
  (qzero qadd qmul canonical represents ofGaussian qadd_canonical qmul_canonical)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalL1 (rawDen rawGaussian raw_represents subst_rawDen)
open GaussianRationalNaturalScale (natScale natScale_canonical)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open RationalSupMetric (denominatorOf)
open GaussianRationalReciprocal (qone)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_elim all_intro eqb_cases eq_of_eqb one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "subst_entry" => Foundations.MasterCertificate.subst_entry
local notation "subst_length" => Foundations.SequenceComposition.subst_length

/-- Both component denominators of the actual normalized Gaussian code are one. -/
def integral (q : PTm n) : Fm PTm n := rawDen q ≐ one
ipra_subst integral

theorem integral_congr {q r : PTm n} (e : Γ ⊢[PRAAx] q ≐ r) (h : Γ ⊢[PRAAx] integral q) :
    Γ ⊢[PRAAx] integral r := by
  have d : Γ ⊢[PRAAx] rawDen q ≐ rawDen r := by ipra_congr (rawDen (var 0) : PTm 1) with [e]
  exact d.eqSymm.eqTrans h

theorem integral_represents (q : PTm n) (h : Γ ⊢[PRAAx] integral q) :
    Γ ⊢[PRAAx] represents q (rawGaussian q) one :=
  GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) h (raw_represents q)

theorem integral_of_gaussian (a : PTm n) : Γ ⊢[PRAAx] integral (ofGaussian a one) := by
  let A := normalize (ComplexLogarithmRemainder.re a) one
  let B := normalize (ComplexLogarithmRemainder.im a) one
  have den (x y : PTm n) (h : Γ ⊢[PRAAx] x ≐ y) :
      Γ ⊢[PRAAx] denominatorOf x ≐ denominatorOf y := congrSucc (congrSnd h)
  exact (congrMul ((den _ A (fst_pair A B)).eqTrans (normalize_unit_denominator _))
    ((den _ B (snd_pair A B)).eqTrans (normalize_unit_denominator _))).eqTrans (by ipra_ring)

theorem integral_from_representation (q a : PTm n) (hc : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] represents q a one) : Γ ⊢[PRAAx] integral q :=
  integral_congr (GaussianRationalHorner.canonical_unique q (ofGaussian a one) a one hc
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _)) (le_refl _) h
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))).eqSymm (integral_of_gaussian a)

theorem integral_zero : Γ ⊢[PRAAx] integral (qzero : PTm n) := integral_of_gaussian _
theorem integral_one : Γ ⊢[PRAAx] integral (qone : PTm n) := integral_of_gaussian _

theorem integral_add {q r : PTm n} (hq : Γ ⊢[PRAAx] integral q) (hr : Γ ⊢[PRAAx] integral r) :
    Γ ⊢[PRAAx] integral (qadd q r) :=
  integral_from_representation _ _ (qadd_canonical _ _)
    (GaussianRationalHorner.qadd_represents _ _ _ _ one (le_refl _) (integral_represents q hq) (integral_represents r hr))

theorem integral_sub {q r : PTm n} (hq : Γ ⊢[PRAAx] integral q) (hr : Γ ⊢[PRAAx] integral r) :
    Γ ⊢[PRAAx] integral (qsub q r) :=
  integral_from_representation _ _ (qsub_canonical _ _)
    (GaussianRationalMetric.qsub_represents _ _ _ _ one (le_refl _) (integral_represents q hq) (integral_represents r hr))

theorem integral_mul {q r : PTm n} (hq : Γ ⊢[PRAAx] integral q) (hr : Γ ⊢[PRAAx] integral r) :
    Γ ⊢[PRAAx] integral (qmul q r) :=
  integral_from_representation _ _ (qmul_canonical _ _)
    (GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (by ipra_ring)
      (GaussianRationalHorner.qmul_represents _ _ _ _ one one (le_refl _) (le_refl _)
        (integral_represents q hq) (integral_represents r hr)))

theorem integral_scale (w q : PTm n) (h : Γ ⊢[PRAAx] integral q) : Γ ⊢[PRAAx] integral (natScale w q) :=
  integral_from_representation _ _ (natScale_canonical _ _)
    (GaussianRationalNaturalScale.natScale_represents _ _ _ one (le_refl _) (integral_represents q h))

def integralBody : PTm 2 := eqb (rawDen (entry (var 1) (var 0))) one

/-- A quantifier-free test on the entire actual coefficient buffer. -/
def integralRows (C : PTm n) : Fm PTm n := allB integralBody (length C) C ≐ one
ipra_subst integralRows [subst_length]

private theorem body_at (C i : PTm n) :
    inst2 integralBody i C = eqb (rawDen (entry C i)) one := by
  simp only [integralBody, inst2, subst_eqb, subst_rawDen, subst_entry, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem integral_row_at (C i : PTm n) (h : Γ ⊢[PRAAx] integralRows C) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] integral (entry C i) := by
  have hb : Γ ⊢[PRAAx] neg (eqb (rawDen (entry C i)) one ≐ zero) := by
    simpa only [body_at] using all_elim integralBody h hi
  exact .orE (eqb_cases (rawDen (entry C i)) one) (.botE _ (hb.wk.impE Prf.hyp0)) (eq_of_eqb Prf.hyp0)

theorem integral_rows_intro (C : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length C)) ⟶ integral (entry (Syn.shift C) (var 0)))) :
    Γ ⊢[PRAAx] integralRows C := by
  apply all_intro integralBody
  refine .allI (.impI (.impI ?_))
  let C₁ := Syn.shift C
  let i : PTm (n+1) := var 0
  let Δ := (inst2 integralBody i C₁ ≐ zero) :: lt i (Syn.shift (length C)) :: Γ.map Fm.shift
  have row : Δ ⊢[PRAAx] integral (entry C₁ i) := h.allOpen.wk.wk.impE Prf.hyp1
  have pass : Δ ⊢[PRAAx] inst2 integralBody i C₁ ≐ one := by
    simpa only [body_at] using eqb_of_eq row
  exact one_ne_zero _ (pass.eqSymm.eqTrans Prf.hyp0)

theorem integral_rows_congr {C D : PTm n} (e : Γ ⊢[PRAAx] C ≐ D) (h : Γ ⊢[PRAAx] integralRows C) :
    Γ ⊢[PRAAx] integralRows D := by
  have body : Γ ⊢[PRAAx] allB integralBody (length C) C ≐ allB integralBody (length D) D := by
    ipra_congr (allB integralBody (length (var 0)) (var 0) : PTm 1) with [e]
  exact body.eqSymm.eqTrans h

end LeanProofs.IPRA.Analysis.GaussianRationalIntegralRows
