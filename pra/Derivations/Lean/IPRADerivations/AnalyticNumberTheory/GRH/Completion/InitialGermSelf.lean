import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WideCapAssembly
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormOrder
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Core.Signum

/-!
# The stage-zero self germ: the window's own Taylor polynomial as the germ of the stage zero

Notation of `FinitePolePilotDisk` and `WideCapAssembly`: a weight program `w`, an argument program
`a`, a window program `Nw` of `(stage, demand, datum)`, the degree program `Dg = degreeProgram`
(`d = ⌊p/5⌋ ∸ 1`), and the Taylor polynomial of degree `d` of the finite quadrature of the stage
zero at the demand `p`,

  `F_p = buffer w a (Dg(0,p,x)) (Nw(0,p,x)) (0,x)`,   coefficients `∑_(i<N) w_i a_i^j / j!`.

The germ program `G` of the continuation is a free program of `(stage, demand, datum)`. Its stage
zero is constrained by two hypotheses of the pole chain: `hC₀` (its length) and `initial` (its
agreement with `F_p` within `2^(-p)` on `|z| ≤ 1/8`). This module takes the cheapest choice:

* `selfGerm w a Nw`: the program `(p, x) ↦ F_p` (`self_germ_at`);
* `stageGerm G₀ G'`: the program `G₀(p,x) · (1 ∸ t) + G'(t,p,x) · sg t`, equal to `G₀(p,x)` at the
  stage zero (`stage_germ_zero`) and to `G'` at every later stage (`stage_germ_succ`); the germs of
  the stages `t ≥ 1` stay free.

Proved here, as object derivations for free terms:

* `self_agreement`, `agreement_of_eq`: `innerAgreement F C p` when `F = C` (error zero);
* `length_of_eq`, `canonical_of_eq`, `disk_cap_of_eq`, `overlap_of_eq`: transport of the germ
  formulas along an equality of polynomial codes;
* `self_length`, `self_canonical`: the self germ has length `d + 1` and canonical coefficients, at
  every demand `p`;
* `initial_of_zero`, `length_of_zero`: **`initial` and `hC₀` for every germ program `G` whose
  stage-zero value at the demand `p₀` equals `F_(p₀)`**, in the exact form of the pole chain;
* `stage_initial`, `stage_length`: the same for `G = stageGerm (selfGerm w a Nw) G'`, with no
  hypothesis;
* `stage_zero_germ_inputs`: the wide germ inputs of the stage zero (`wideGermInputs … zero k x`) for
  `G = stageGerm (selfGerm w a Nw) G'` from three statements: the cap `|F_p| ≤ cap(0,x)` on
  `|z| ≤ 32`, the length of `G'(1,k,x)`, and the overlap of `G'(1,k,x)` with `F_p` (the length and
  the canonical form of the stage-zero germ are discharged).

Not proved here (explicit hypotheses of `stage_zero_germ_inputs`): the radius-32 cap of the self
germ `diskCap F_p 32 1 (cap(0,x)) 1`, the length `hC₁` of the germ of the stage one and the overlap
`chartOverlap G'(1,k,x) F_p (k+2)`. The first is an upper bound for a positive finite exponential
sum at the displacement `32` (every coefficient of `F_p` is a nonnegative real, so
`|F_p(z)| ≤ ∑_i w_i E_(d+1)(32 a_i)` on `|z| ≤ 32`); the second and third constrain the free germ of
the stage one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InitialGermSelf

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open ActualScheduleClock (degreeProgram)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open PrimeRemainderLaplaceCoefficientBuffer (buffer buffer_length coefficient_canonical subst_buffer)
open WideCapAssembly (wideGermInputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The programs -/

/-- **The stage-zero self germ** in the variables `(demand, datum)`: the Taylor polynomial of
degree `Dg(0,p,x)` of the quadrature over the window `Nw(0,p,x)` at the stage datum `(0,x)`. -/
def selfGerm (weight argument : PTm 2) (Nw : PTm 3) : PTm 2 :=
  buffer weight argument (inst3 degreeProgram zero (var 0) (var 1)) (inst3 Nw zero (var 0) (var 1))
    (pairT zero (var 1))

theorem self_germ_at (weight argument : PTm 2) (Nw : PTm 3) (p x : PTm n) :
    inst2 (selfGerm weight argument Nw) p x =
      buffer weight argument (inst3 degreeProgram zero p x) (inst3 Nw zero p x) (pairT zero x) := by
  simp [selfGerm, inst2, subst_buffer, LeanProofs.IPRA.subst_pairT]

/-- **The germ program with a prescribed stage zero**: `G₀(p,x)` at the stage `0`, `G'(t,p,x)` at
every stage `t ≥ 1`. -/
def stageGerm (G₀ : PTm 2) (G' : PTm 3) : PTm 3 :=
  inst2 G₀ (var 1) (var 2)*monus (succ zero) (var 0)+G'*Signum.sg (var 0)

theorem stage_germ_at (G₀ : PTm 2) (G' : PTm 3) (t p x : PTm n) :
    inst3 (stageGerm G₀ G') t p x = inst2 G₀ p x*monus (succ zero) t+inst3 G' t p x*Signum.sg t := by
  show Syn.subst ![t,p,x] (stageGerm G₀ G') = _
  simp [stageGerm]
  rfl

theorem stage_germ_zero (G₀ : PTm 2) (G' : PTm 3) (p x : PTm n) :
    Γ ⊢[PRAAx] inst3 (stageGerm G₀ G') zero p x ≐ inst2 G₀ p x := by
  rw [stage_germ_at]
  have e1 : Γ ⊢[PRAAx] monus (succ zero) (zero : PTm n) ≐ succ zero := monus_zero _
  exact (congrAdd (congrMul (.eqRefl _) e1) (congrMul (.eqRefl _) Signum.sg_zero)).eqTrans (by ipra_ring)

theorem stage_germ_succ (G₀ : PTm 2) (G' : PTm 3) (s p x : PTm n) :
    Γ ⊢[PRAAx] inst3 (stageGerm G₀ G') (succ s) p x ≐ inst3 G' (succ s) p x := by
  rw [stage_germ_at]
  have e1 : Γ ⊢[PRAAx] monus (succ zero) (succ s) ≐ zero := (succ_monus_succ _ _).eqTrans (zero_monus _)
  exact (congrAdd (congrMul (.eqRefl _) e1) (congrMul (.eqRefl _) (Signum.sg_succ s))).eqTrans (by ipra_ring)

/-! ### Transport of the germ formulas along an equality of codes -/

/-- Agreement of a polynomial with itself: the error is zero. -/
theorem self_agreement (F p : PTm n) : Γ ⊢[PRAAx] innerAgreement F F p := by
  unfold innerAgreement
  refine .allI (.impI ?_)
  exact bound_congr (GaussianCoefficientNormOrder.qsub_self _).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianMonicResidualRadius.zero_bounded _ _ (unit_positive _))

theorem agreement_of_eq (F C p : PTm n) (h : Γ ⊢[PRAAx] F ≐ C) : Γ ⊢[PRAAx] innerAgreement F C p := by
  have e := Prf.eqSubst (innerAgreement (var 0) (var 1) (var 2) : Fm PTm 3) ![F, F, p] ![F, C, p]
    (fun i => by fin_cases i <;> first | exact (h : Γ ⊢[PRAAx] F ≐ C) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_innerAgreement] using self_agreement (Γ := Γ) F p)
  simpa [subst_innerAgreement] using e

theorem length_of_eq (C C' L : PTm n) (h : Γ ⊢[PRAAx] C ≐ C') (hL : Γ ⊢[PRAAx] length C' ≐ L) :
    Γ ⊢[PRAAx] length C ≐ L := by
  have e : Γ ⊢[PRAAx] length C ≐ length C' := by ipra_congr (length (var 0) : PTm 1) with [h]
  exact e.eqTrans hL

theorem canonical_of_eq (C C' d J : PTm n) (h : Γ ⊢[PRAAx] C ≐ C')
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C' d J) : Γ ⊢[PRAAx] canonicalCoefficients C d J := by
  have e := Prf.eqSubst (canonicalCoefficients (var 0) (var 1) (var 2) : Fm PTm 3) ![C', d, J] ![C, d, J]
    (fun i => by fin_cases i <;> first | exact (h.eqSymm : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_canonicalCoefficients] using hc)
  simpa [subst_canonicalCoefficients] using e

theorem disk_cap_of_eq (C C' R S A D : PTm n) (h : Γ ⊢[PRAAx] C ≐ C')
    (hc : Γ ⊢[PRAAx] diskCap C' R S A D) : Γ ⊢[PRAAx] diskCap C R S A D := by
  have e := Prf.eqSubst (diskCap (var 0) (var 1) (var 2) (var 3) (var 4) : Fm PTm 5)
    ![C', R, S, A, D] ![C, R, S, A, D]
    (fun i => by fin_cases i <;> first | exact (h.eqSymm : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_diskCap] using hc)
  simpa [subst_diskCap] using e

theorem overlap_of_eq (New New' Old Old' e : PTm n) (hN : Γ ⊢[PRAAx] New ≐ New') (hO : Γ ⊢[PRAAx] Old ≐ Old')
    (hc : Γ ⊢[PRAAx] chartOverlap New' Old' e) : Γ ⊢[PRAAx] chartOverlap New Old e := by
  have r := Prf.eqSubst (chartOverlap (var 0) (var 1) (var 2) : Fm PTm 3) ![New', Old', e] ![New, Old, e]
    (fun i => by fin_cases i <;> first | exact (hN.eqSymm : Γ ⊢[PRAAx] _ ≐ _) | exact (hO.eqSymm : Γ ⊢[PRAAx] _ ≐ _) | exact (Prf.eqRefl _ : Γ ⊢[PRAAx] _ ≐ _))
    (by simpa [subst_chartOverlap] using hc)
  simpa [subst_chartOverlap] using r

/-! ### The self germ -/

theorem self_length (weight argument : PTm 2) (Nw : PTm 3) (p x : PTm n) :
    Γ ⊢[PRAAx] length (inst2 (selfGerm weight argument Nw) p x) ≐ succ (inst3 degreeProgram zero p x) := by
  rw [self_germ_at]
  exact buffer_length _ _ _ _ _

theorem self_canonical (weight argument : PTm 2) (Nw : PTm 3) (p x : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (inst2 (selfGerm weight argument Nw) p x) (inst3 degreeProgram zero p x)
      (succ (inst3 degreeProgram zero p x)) := by
  rw [self_germ_at]
  unfold canonicalCoefficients
  refine .allI (.impI ?_)
  simp only [Syn.shift, subst_buffer, PTm.subst_succ]
  exact coefficient_canonical _ _ _ _ _ _ Prf.hyp0

/-! ### `initial` and `hC₀` -/

/-- **`initial` from the stage-zero value of the germ**: if `G(0,p₀,x) = F_(p₀)` then the window
agrees with the germ on `|z| ≤ 1/8` at every precision, in particular at `2^(-p₀)`. -/
theorem initial_of_zero (weight argument : PTm 2) (Nw G : PTm 3) (p₀ x : PTm n)
    (hzero : Γ ⊢[PRAAx] inst3 G zero p₀ x ≐ inst2 (selfGerm weight argument Nw) p₀ x) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer weight argument (inst3 degreeProgram zero p₀ x) (inst3 Nw zero p₀ x) (pairT zero x))
      (inst3 G zero p₀ x) p₀ := by
  rw [self_germ_at] at hzero
  exact agreement_of_eq _ _ _ hzero.eqSymm

/-- **`hC₀` from the stage-zero value of the germ.** -/
theorem length_of_zero (weight argument : PTm 2) (Nw G : PTm 3) (p₀ x : PTm n)
    (hzero : Γ ⊢[PRAAx] inst3 G zero p₀ x ≐ inst2 (selfGerm weight argument Nw) p₀ x) :
    Γ ⊢[PRAAx] length (inst3 G zero p₀ x) ≐ succ (inst3 degreeProgram zero p₀ x) :=
  length_of_eq _ _ _ hzero (self_length weight argument Nw p₀ x)

/-- `initial` for the stage germ with the self germ at the stage zero: no hypothesis. -/
theorem stage_initial (weight argument : PTm 2) (Nw G' : PTm 3) (p₀ x : PTm n) :
    Γ ⊢[PRAAx] innerAgreement
      (buffer weight argument (inst3 degreeProgram zero p₀ x) (inst3 Nw zero p₀ x) (pairT zero x))
      (inst3 (stageGerm (selfGerm weight argument Nw) G') zero p₀ x) p₀ :=
  initial_of_zero weight argument Nw _ p₀ x (stage_germ_zero _ G' p₀ x)

/-- `hC₀` for the stage germ with the self germ at the stage zero: no hypothesis. -/
theorem stage_length (weight argument : PTm 2) (Nw G' : PTm 3) (p₀ x : PTm n) :
    Γ ⊢[PRAAx] length (inst3 (stageGerm (selfGerm weight argument Nw) G') zero p₀ x) ≐
      succ (inst3 degreeProgram zero p₀ x) :=
  length_of_zero weight argument Nw _ p₀ x (stage_germ_zero _ G' p₀ x)

/-! ### The germ inputs of the stage zero -/

/-- **The wide germ inputs of the stage zero for the self germ.** With `p = D(0,k,x)` and
`F_p = buffer w a (Dg(0,p,x)) (Nw(0,p,x)) (0,x)`: the radius-32 cap of `F_p`, the length of the germ
`G'(1,k,x)` of the stage one and its overlap with `F_p` give `wideGermInputs` at the stage zero for
`G = stageGerm (selfGerm w a Nw) G'`. -/
theorem stage_zero_germ_inputs (weight argument : PTm 2) (Nw G' : PTm 3) (cap : PTm 2) (D : PR 3) (k x : PTm n)
    (cap₀ : Γ ⊢[PRAAx] diskCap
      (buffer weight argument (inst3 degreeProgram zero (ap3 D zero k x) x) (inst3 Nw zero (ap3 D zero k x) x)
        (pairT zero x)) (num 32) one (inst2 cap zero x) one)
    (hC₁ : Γ ⊢[PRAAx] length (inst3 G' (succ zero) k x) ≐ succ (inst3 degreeProgram (succ zero) k x))
    (overlap : Γ ⊢[PRAAx] chartOverlap (inst3 G' (succ zero) k x)
      (buffer weight argument (inst3 degreeProgram zero (ap3 D zero k x) x) (inst3 Nw zero (ap3 D zero k x) x)
        (pairT zero x)) (k+two)) :
    Γ ⊢[PRAAx] wideGermInputs (stageGerm (selfGerm weight argument Nw) G') cap D zero k x := by
  let p := ap3 D zero k x
  let G := stageGerm (selfGerm weight argument Nw) G'
  have e0 : Γ ⊢[PRAAx] inst3 G zero p x ≐ inst2 (selfGerm weight argument Nw) p x := stage_germ_zero _ G' p x
  have e1 : Γ ⊢[PRAAx] inst3 G (succ zero) k x ≐ inst3 G' (succ zero) k x := stage_germ_succ _ G' zero k x
  have hl := length_of_eq _ _ _ e0 (self_length weight argument Nw p x)
  have hc := canonical_of_eq _ _ _ _ e0 (self_canonical weight argument Nw p x)
  rw [self_germ_at] at e0
  have hd := disk_cap_of_eq _ _ _ _ _ _ e0 cap₀
  have hl₁ := length_of_eq _ _ _ e1 hC₁
  have ho := overlap_of_eq _ _ _ _ _ e1 e0 overlap
  simp only [wideGermInputs]
  exact .andI hl (.andI hc (.andI hd (.andI hl₁ ho)))

#print axioms stage_initial
#print axioms stage_length
#print axioms stage_zero_germ_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InitialGermSelf
