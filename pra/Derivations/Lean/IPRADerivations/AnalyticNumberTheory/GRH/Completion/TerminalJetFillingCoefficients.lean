import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetFillingDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetHomogeneous

/-! Use the stored signed numerator of either coordinate of a Gaussian rational filling coefficient. A nonzero numerator forces support, so its decoded factorial term has the required homogeneous degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianRationalHorner (qzero represents_congr zero_represents)
open GaussianRootAlgebra (equal_refl re_zero im_zero)
open ComplexLogarithmRemainder (zeroCode)
open RationalSupMetric (numeratorOf)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (imag : Bool) (q : PTm n) :=
  if imag then numeratorOf (sndT q) else numeratorOf (fstT q)

theorem coordinate_zero (imag : Bool) (q : PTm n) (h : Γ ⊢[PRAAx] q ≐ qzero) :
    Γ ⊢[PRAAx] ZT.eq (coordinate imag q) (ZT.ofNat zero) := by
  have rep := represents_congr h.eqSymm (equal_refl zeroCode) (.eqRefl _) (zero_represents one)
  apply ZT.derive
  cases imag
  · have e := ZT.toZ_eq rep.andE₁
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,re_zero] at e
    simp only [coordinate,Bool.false_eq_true,if_false,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ipra_simps
    linear_combination -e
  · have e := ZT.toZ_eq rep.andE₂
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,im_zero] at e
    simp only [coordinate,if_true,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ipra_simps
    linear_combination -e

def coefficient (F d T i : PTm n) :=
  exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i
ipra_subst coefficient [subst_exponentCoefficient,subst_fillingPolynomial,subst_fillingHorizon]

variable (imag : Bool) (F d T N : PTm 1)

def coordinates : ZB :=
  let q := coordinate imag (coefficient (inst1 F (var 1)) (inst1 d (var 1))
    (inst1 T (var 1)) (var 0))
  ⟨q.pos,q.neg⟩

theorem coordinates_at (i y : PTm n) :
    (coordinates imag F d T).val i y =
      coordinate imag (coefficient (inst1 F y) (inst1 d y) (inst1 T y) i) := by
  cases imag <;>
    simp only [coordinates,coordinate,Bool.false_eq_true,if_true,if_false,numeratorOf,ZB.val,inst2,
      subst_fstT,subst_sndT,subst_coefficient,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one]

def exponents : PTm 2 :=
  degreeCounts (succ (inst1 T (var 1))) (var 0) (inst1 N (var 1))

theorem exponents_at (i y : PTm n) :
    inst2 (exponents T N) i y = degreeCounts (succ (inst1 T y)) i (inst1 N y) := by
  simp only [exponents,inst2,subst_degreeCounts,PTm.subst_succ,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem coordinates_homogeneous (m y : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y)) :
    Γ ⊢[PRAAx] homogeneous (exponents T N) (coordinates imag F d T) N
      (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) m y := by
  unfold homogeneous
  ipra_enter [hi] with [labels,radix] using [subst_columnsLabelRange,subst_traceHeightSum,subst_inst1]
  rw [coordinates_at,exponents_at]
  ipra_cases (eq_or_ne (coefficient (inst1 F (Syn.shift y)) (inst1 d (Syn.shift y))
    (inst1 T (Syn.shift y)) (var 0)) qzero) as [zeroCoeff,support] with [labels,radix]
  · exact .orI₁ (coordinate_zero imag _ zeroCoeff)
  · exact .orI₂ (filling_degree _ _ _ _ _ support labels radix)

def fillingJet (G : ZB) (y : PTm n) :=
  let m := succ (fillingHorizon (inst1 F y) (succ (inst1 T y)) (inst1 d y))
  jet (factorialTerms (exponents T N) N) (coordinates imag F d T) G m y

theorem filling_jet_dvd (G : ZB) (p L y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (pw p L)) :
    let D := traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)
    Γ ⊢[PRAAx] dvd (pw p (degreeExponent p L (inst1 N y) D))
      (zabs (fillingJet imag F d T N G y)) :=
  homogeneous_jet_dvd (exponents T N) (coordinates imag F d T) G N p L _
    (succ (fillingHorizon (inst1 F y) (succ (inst1 T y)) (inst1 d y))) y hp small
    (coordinates_homogeneous imag F d T N _ y labels radix)

theorem filling_jet_bound (G : ZB) (p L y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y))
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (inst1 T y))
    (small : Γ ⊢[PRAAx] lt (traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)) (pw p L))
    (nz : Γ ⊢[PRAAx] le one (zabs (fillingJet imag F d T N G y))) :
    let D := traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)
    Γ ⊢[PRAAx] le D (monus p one*
      (Valuation.val p (zabs (fillingJet imag F d T N G y))+inst1 N y*L)) :=
  homogeneous_jet_bound (exponents T N) (coordinates imag F d T) G N p L _
    (succ (fillingHorizon (inst1 F y) (succ (inst1 T y)) (inst1 d y))) y hp small
    (coordinates_homogeneous imag F d T N _ y labels radix) nz

#print axioms coordinate_zero
#print axioms coordinates_at
#print axioms exponents_at
#print axioms coordinates_homogeneous
#print axioms filling_jet_dvd
#print axioms filling_jet_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDivisibility
