import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicFactor
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerGeometricBound
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormEntries
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalL1Algebra

/-! A finite integer computed from the stored cofactors bounds their
actual Horner values uniformly at every native generator observation. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCofactorCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicExactDivides (divisorMonic subst_divisorMonic)
open GaussianCoefficientL1 (coefficientNorm)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalHornerGeometricBound (growth)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalLE)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalVacuumCyclotomicPowers (generator cap)
open TerminalVacuumCyclotomicFactor (cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def numeratorCap (r : PTm n) := succ (numeratorOf r).pos

private theorem rational_cap (r : PTm n) : Γ ⊢[PRAAx] rationalLE r (natCode (numeratorCap r)) := by
  let A := numeratorCap r
  let D := denominatorOf r
  let z := numeratorOf r
  have hd := RationalArgmin.denominator_positive (Γ := Γ) r
  apply RationalArithmetic.order_of_representations r (natCode A) z (ZT.ofNat A) D one
    (RationalRepresentations.represents_self r) (natCode_represents A) hd (le_refl _)
  change Γ ⊢[PRAAx] le ((z.pos*one+z.neg*zero)+(A*zero+zero*D))
    ((A*D+zero*zero)+(z.pos*zero+z.neg*one))
  have budget : Γ ⊢[PRAAx] le z.pos (A*D+z.neg) :=
    le_trans (le_succ_self z.pos) (le_trans
      (le_congr (Common.mul_one_right A) (.eqRefl (A*D)) (mul_le_mul_left A hd)) (le_add_right (A*D) z.neg))
  exact le_congr (by ipra_ring) (by ipra_ring) budget

def coefficientCap (C : PTm n) := numeratorCap (coefficientNorm C)

def evaluationCap (C : PTm n) := coefficientCap C*growth (two*cap) (length C)

def rowCap (j : PTm n) := evaluationCap (divisorMonic j)

def body : PTm 2 := rowCap (var 0)

def uniformCap (P : PTm n) := succ (ap2 (sumF body) P zero)

ipra_subst numeratorCap [numeratorOf]
ipra_subst coefficientCap [subst_numeratorCap,GaussianCoefficientL1.subst_coefficientNorm]
ipra_subst evaluationCap [subst_coefficientCap,GaussianRationalHornerGeometricBound.subst_growth,
  TerminalVacuumCyclotomicPowers.cap,pw,PTm.subst_num,two,subst_length]
ipra_subst rowCap [subst_evaluationCap,subst_divisorMonic]
ipra_subst uniformCap [subst_ap2]

theorem cap_positive (P : PTm n) : Γ ⊢[PRAAx] le one (uniformCap P) := Common.one_le_succ _

/-- Each original entry is bounded by the integer cap computed from
the entire stored coefficient list. -/
theorem coefficient_bound (C i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] bounded (entry C i) (coefficientCap C) one :=
  GaussianCoefficientNormEntries.bounded_coefficient_entry C i (coefficientCap C) one (le_refl _)
    (rational_cap (coefficientNorm C)) hi

/-- A polynomial's stored coefficient list alone computes a uniform
upper bound for its Horner values at all generator observations. -/
theorem evaluation_bound (C p P a : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (evaluate C (generator p P a)) (evaluationCap C) one := by
  let z := generator p P a
  have hr := le_of_lt (div_mod_at (x := a) (Common.pos_of_one_le hP)).andE₂
  have hz : Γ ⊢[PRAAx] bounded z cap one := CharacterRootWrappedProduct.root_sample_bounded p P (rem a P) hP hr
  exact GaussianRationalHornerGeometricBound.evaluation_bound C z (coefficientCap C) (two*cap)
    (rational_cap (coefficientNorm C)) (GaussianRationalL1Algebra.qL1_of_bounded z cap one (le_refl _) hz)

/-- The upper bound covers every smaller computed cofactor, at all
observation clocks and for all residue labels of the same conductor. -/
theorem cofactor_bound (p P a j : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hj : Γ ⊢[PRAAx] lt j P) :
    Γ ⊢[PRAAx] bounded (cofactor j (generator p P a)) (uniformCap P) one := by
  have read : inst2 body j zero = rowCap j := by
    simp only [body,inst2,subst_rowCap,Syn.subst_var,Matrix.cons_val_zero]
  have below := term_le_sum body (x := zero) hj
  rw [read] at below
  exact bounded_radius_mono_one (le_trans below (le_succ_self _)) (evaluation_bound (divisorMonic j) p P a hP)

/-- Each proper factor is separated at a denominator computed from
the conductor alone. -/
theorem proper_factor (p P a j t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) (hj : Γ ⊢[PRAAx] lt (succ j) P)
    (hp : Γ ⊢[PRAAx] le (TerminalVacuumCyclotomicSeparation.clock P t) p)
    (hexact : Γ ⊢[PRAAx] CyclotomicExactDivides.exactAt j) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (TerminalVacuumCyclotomicFactor.factor j (generator p P a)) one
      (TerminalVacuumCyclotomicSeparation.denominator P*uniformCap P) :=
  TerminalVacuumCyclotomicFactor.proper_factor p P a j t (uniformCap P) hP unitAct hj hp hexact
    (cap_positive P) (cofactor_bound p P a j hP (lt_of_lt_of_le (le_refl (succ j)) (le_of_lt hj)))

#print axioms coefficient_bound
#print axioms evaluation_bound
#print axioms cofactor_bound
#print axioms proper_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCofactorCap
