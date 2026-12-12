import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossInverse

/-! Replace both polynomial identities of the crossed determinant
certificate by two finite remainder checks on rational vectors.
The derivative test assumes that X is a unit in the quotient.
The unmodified identity-based interface also covers X itself. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (monic_length monic_head values_length)
open GaussianRationalEulerDerivative (eulerCoefficients)
open GaussianRationalPolynomialBuffers (appendZero)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalCrossInverse (inverse cofactor)
open TerminalCrossRemainder (coefficients)
open TerminalCrossScalar (rows)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)

variable {Γ : List (Fm PTm 1)}

structure Witness where
  derivativeInverse : PTm 1
  scalarInverse : PTm 1
  T : PTm 1
  c : PTm 1
  blocks : PTm 1
  N : PTm 1
  E : PTm 1
  a : ZT 1
  e : ZT 1

namespace Model

variable (w : Model)

def vector (v : PTm 1) := coefficients (rows v w.degree) w.degree

def tests (s : Witness) :=
  let m := w.degree
  let C := polynomial w.norm.F m
  let V := w.vector s.derivativeInverse
  let W := w.vector s.scalarInverse
  inverse C m V (pred m) (eulerCoefficients C m) m ⋏
    inverse C m W (pred m) (coefficients w.norm.G m) (pred m)

def sample (s : Witness) : Sample :=
  let m := w.degree
  let C := polynomial w.norm.F m
  let V := w.vector s.derivativeInverse
  let W := w.vector s.scalarInverse
  ⟨cofactor C m V (pred m) (eulerCoefficients C m) m,appendZero V,
    cofactor C m W (pred m) (coefficients w.norm.G m) (pred m),W,
    s.T,s.c,s.blocks,s.N,s.E,s.a,s.e⟩

theorem identities (s : Witness) (hm : Γ ⊢[PRAAx] le one w.degree)
    (h : Γ ⊢[PRAAx] w.tests s) : Γ ⊢[PRAAx] w.polynomials (w.sample s) := by
  let m := w.degree
  let C := polynomial w.norm.F m
  have full := monic_length (Γ := Γ) (coefficientRows w.norm.F m) m (embed scalarZero)
  have head := monic_head (Γ := Γ) (coefficientRows w.norm.F m) m (embed scalarZero)
  have split : Γ ⊢[PRAAx] m ≐ succ (monus m one) := (eq_add_of_le hm).eqTrans (by ipra_ring)
  have back := (congrSucc ((congrPred split).eqTrans (pred_succ _))).eqTrans split.eqSymm
  have len (v : PTm 1) : Γ ⊢[PRAAx] Foundations.SequenceComposition.length (coefficients v m) ≐ succ (pred m) :=
    (values_length _ m _).eqTrans back.eqSymm
  exact .andI
    (TerminalCrossInverse.separable C m (w.vector s.derivativeInverse) (pred m)
      hm full head (len (rows s.derivativeInverse m)) h.andE₁)
    (TerminalCrossInverse.identity C m (w.vector s.scalarInverse) (pred m) (coefficients w.norm.G m) (pred m)
      hm full head (len (rows s.scalarInverse m)) (len w.norm.G) h.andE₂)

theorem finite (s : Witness) (M q r J : PTm 1) (b g : ZT 1)
    (hL : w.weights.baseLogNum = logNumerator M q w.weights.far)
    (hF : w.weights.baseLogDen = logDenominator M w.weights.far)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (tests : Γ ⊢[PRAAx] w.tests s)
    (obs : Γ ⊢[PRAAx] w.observations (w.sample s) r b)
    (src : Γ ⊢[PRAAx] w.source M q)
    (price : Γ ⊢[PRAAx] w.payment (w.sample s) r J b g) :
    Γ ⊢[PRAAx] (w.norm.ceiling r b).nonzero ⋏ (w.norm.ceiling r b).determinant :=
  w.paid (w.sample s) M q r J b g hL hF guards (w.identities s guards.andE₁ tests) obs src price

#print axioms identities
#print axioms finite

end Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCertificate
