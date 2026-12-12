import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCoprime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalProjectorComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceTarget

/-! Supply the norm in the selected projector comparison from
a rational matrix of polynomials. The gain lower estimate is
charged at exactly the selected rank. The two polynomial identities
and entry comparison use one field polynomial and one determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCertificate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExactMonicSampleSeparation (bezoutIdentity)
open PrimeRemainderCofinalWeightBase (logNumerator logDenominator)
open Products (fact)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossEntries (charge)
open TerminalCrossProduct (conditions)
open TerminalCrossRemainder (coefficients)
open TerminalCrossScalar (rows scalar ready reduced)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalProjectorComparison (Norm)
open TerminalSourceCredit (levelBudget count)
open TerminalSourceGain (mesh length)

variable {Γ : List (Fm PTm 1)}

structure Model where
  F : PTm 1
  degree : PTm 1
  A : PTm 1
  k : PTm 1
  d : PTm 1
  power : PTm 1
  denominator : PTm 1
  weights : SourceData

structure Sample where
  P : PTm 1
  Q : PTm 1
  U : PTm 1
  V : PTm 1
  T : PTm 1
  c : PTm 1
  blocks : PTm 1
  N : PTm 1
  E : PTm 1
  a : ZT 1
  e : ZT 1

namespace Model

variable (w : Model)

def norm : Norm :=
  ⟨rows w.F w.degree,scalar w.F w.degree w.A w.k w.d,w.power,w.degree,w.denominator,w.weights⟩

def matrix := embeddedTable w.A w.k w.d
def error (s : Sample) := charge w.norm.F w.degree w.matrix w.k w.d s.E
def exponent (s : Sample) (r : PTm 1) := completionExponent w.k r s.a s.e

def polynomials (s : Sample) :=
  let f := polynomial w.norm.F w.degree
  bezoutIdentity f s.P s.Q ⋏ TerminalCrossCoprime.identity f (coefficients w.norm.G w.degree) s.U s.V

def observations (s : Sample) (r : PTm 1) (b : ZT 1) :=
  let z := w.norm.ceiling r b
  le one s.blocks ⋏ le one s.c ⋏ le r w.k ⋏
    conditions s.T s.c s.blocks s.N w.k r w.denominator w.degree s.a s.e ⋏
    z.matrixTests s.P s.Q (z.margin s.U s.V (w.error s)) w.matrix w.k w.d s.E s.T s.c s.blocks s.N

theorem estimates (s : Sample) (r : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (polys : Γ ⊢[PRAAx] w.polynomials s)
    (obs : Γ ⊢[PRAAx] w.observations s r b)
    (price : Γ ⊢[PRAAx] zle (w.exponent s r) (w.norm.ceiling r b).exponent) :
    Γ ⊢[PRAAx] (w.norm.ceiling r b).nonzero ⋏ (w.norm.ceiling r b).determinant := by
  let z := w.norm.ceiling r b
  let B := z.margin s.U s.V (w.error s)
  unfold observations at obs
  ipra_rcases obs as ⟨hb,hc,hr,caps,near⟩
  have hm : Γ ⊢[PRAAx] le one w.degree := guards.andE₁
  have table := embedded_shape (Γ := Γ) w.A w.k w.d
  have red := reduced w.F w.degree w.A w.k w.d hm
  have close := z.comparisons_of_entries s.P s.Q B w.matrix w.k w.d s.E s.T s.c s.blocks s.N
    hm table red near
  have low := z.floors_of_coprime s.P s.Q s.U s.V (w.error s) s.T s.c s.blocks s.N w.k
    hm polys.andE₂ close
  exact z.estimates_of_entries s.P s.Q B w.matrix w.k w.d s.E s.T s.c s.blocks s.N r s.a s.e
    (ready _ _ _ _ _ hm) polys.andE₁ table red hb hc hr guards.andE₂.andE₂ price caps near
    (TerminalCrossCoprime.positive _ _ _ _ _) low

def source (M q : PTm 1) :=
  let u := w.weights
  le two u.lifts ⋏ le (num 8) u.far ⋏ le u.far u.exceptionPrime ⋏ le one M ⋏
    le one q ⋏ le q u.far ⋏ le one u.conductor ⋏ le one u.near ⋏ le u.near u.far ⋏
    le one u.base ⋏ dvd (u.conductor*u.far) u.base

def payment (s : Sample) (r J : PTm 1) (b g : ZT 1) :=
  let u := w.weights
  let D := w.denominator
  levelBudget u (mesh u r (count u) D) (fact (length u r (count u) D)) ⋏ le one J ⋏
    zle g (ZT.ofNat J*ZT.ofNat (TerminalSourceTarget.value u r D)) ⋏
    TerminalSourceTarget.check u r D w.power J (w.exponent s r) b g

theorem affords (s : Sample) (M q r J : PTm 1) (b g : ZT 1)
    (hL : w.weights.baseLogNum = logNumerator M q w.weights.far)
    (hF : w.weights.baseLogDen = logDenominator M w.weights.far)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (src : Γ ⊢[PRAAx] w.source M q)
    (price : Γ ⊢[PRAAx] w.payment s r J b g) :
    Γ ⊢[PRAAx] zle (w.exponent s r) (w.norm.ceiling r b).exponent := by
  unfold source at src
  unfold payment at price
  ipra_rcases src as ⟨hm,hN,hp,hM,hq,inside,hQ,hx,hX,hb,div⟩
  ipra_rcases price as ⟨level,hJ,gain,check⟩
  have funded := TerminalSourceTarget.at_gain w.weights r w.denominator w.power J (w.exponent s r) b g
    hQ hx hX hb div hp hJ gain check
  exact TerminalSourceBudget.lower w.weights M q r w.denominator
    w.power (w.exponent s r) b hL hF guards.andE₂.andE₁ hm hN hp hM hq inside hQ hx hX hb div level funded

theorem paid (s : Sample) (M q r J : PTm 1) (b g : ZT 1)
    (hL : w.weights.baseLogNum = logNumerator M q w.weights.far)
    (hF : w.weights.baseLogDen = logDenominator M w.weights.far)
    (guards : Γ ⊢[PRAAx] (w.norm.ceiling r b).guards)
    (polys : Γ ⊢[PRAAx] w.polynomials s)
    (obs : Γ ⊢[PRAAx] w.observations s r b)
    (src : Γ ⊢[PRAAx] w.source M q)
    (price : Γ ⊢[PRAAx] w.payment s r J b g) :
    Γ ⊢[PRAAx] (w.norm.ceiling r b).nonzero ⋏ (w.norm.ceiling r b).determinant :=
  w.estimates s r b guards polys obs (w.affords s M q r J b g hL hF guards src price)

#print axioms affords
#print axioms estimates
#print axioms paid

end Model
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCertificate
