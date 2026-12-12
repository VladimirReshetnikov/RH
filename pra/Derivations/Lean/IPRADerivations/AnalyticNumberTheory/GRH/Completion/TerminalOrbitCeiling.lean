import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalOrbitComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DeterminantTenRootCap

/-! Feed one monic norm and its computed ceiling into the orbit
comparison. The orbit estimates are independent hypotheses. Only
the determinant size, rank, local exponent estimates and a signed
integer comparison depend on the completion. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength)
open GaussianScalarDeterminant (scalarDet)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMonicScalarNorm (norm embeddedMatrix multiplicationMatrix norm_nonzero_of_full_rank)
open RationalPrimeProductHeight (signedBounds)
open RationalPrimeValuation (nonzero)
open SpreadGreedyScalar (rank translates)
open SpreadRamifiedOrbit (count requirements)
open TerminalAmountReserve (error)
open TerminalJoinNearBound (shortPosHalf shortNegHalf)
open TerminalOrbitComparison (Columns Height)
open TerminalPlaceCeiling (top bottom)
open TerminalPlaceSchedule (balance)
open TerminalSignedHeight (support archimedean reading)
open TerminalSignedProducer (difference)

variable {Γ : List (Fm PTm 1)}

structure Data where
  F : PTm 1
  G : PTm 1
  caps : PTm 1
  extra : PTm 1
  power : PTm 1
  degree : PTm 1
  denominator : PTm 1
  exponent : ZT 1

def target (S : Inputs) (t M : PTm 1) (a : Columns) (H gp gm : PTm 1) :=
  let n := cutoffCoordinate
  let s := count a.blocks a.interior a.factors
  let r := rank S n t M a.preimage a.spanRank a.target s a.datum
  let τ := translates S n t M a.target s
  let vp := shortPosHalf S n t M r H gp (error S n t M r)
  let vm := shortNegHalf S n t M r gm
  difference S n t M r a.target H vp vm gp gm τ s

namespace Data

variable (z : Data)

def rational := norm z.F z.G z.degree
def matrix := embeddedMatrix z.F z.G z.degree
def cutoff := support z.rational z.power z.extra
def mesh := TerminalPlacePrice.mesh z.caps z.cutoff z.degree z.denominator

def height : Height :=
  ⟨z.rational,z.caps,z.extra,z.power,z.degree,top z.denominator z.degree z.exponent,
    bottom z.denominator z.degree z.exponent,z.denominator,binaryLength z.mesh⟩

def guards := le one z.degree ⋏ le one z.power ⋏ le one z.denominator

def full := GaussianRationalRankNullityCriterion.rank z.matrix z.degree z.degree ≐ z.degree
def determinant := bounded (scalarDet z.matrix z.degree) z.height.upperNum z.height.upperDen
def places := signedBounds z.caps z.cutoff z.rational z.power z.degree
def price (b : ZT 1) :=
  balance z.caps z.cutoff z.power z.denominator z.mesh (z.mesh*z.cutoff) z.exponent b

theorem nonzero_of_full (h : Γ ⊢[PRAAx] z.full) : Γ ⊢[PRAAx] nonzero z.rational :=
  RationalDeterminantPrimeProduct.determinant_numerator_positive (multiplicationMatrix z.F z.G z.degree)
    z.degree (norm_nonzero_of_full_rank z.F z.G z.degree h)

theorem estimates (b : ZT 1) (hD : Γ ⊢[PRAAx] le one z.denominator)
    (cap : Γ ⊢[PRAAx] z.determinant) (finite : Γ ⊢[PRAAx] z.price b) :
    let h := z.height
    Γ ⊢[PRAAx] le one h.upperDen ⋏ archimedean h.rational h.power h.upperNum h.upperDen ⋏
      reading h.caps z.cutoff h.power h.degree h.upperNum h.upperDen h.denominator h.precision b := by
  intro h
  have paid := TerminalPlaceCeiling.fixed z.caps z.cutoff z.power z.degree z.denominator z.exponent b hD finite
  exact .andI paid.andE₁ (.andI
    (DeterminantTenRootCap.norm_power_bound_of_determinant_bound z.F z.G z.degree z.power _ _ paid.andE₁ cap)
    paid.andE₂)

theorem checks (S : Inputs) (t M : PTm 1) (a : Columns) (H gp gm : PTm 1)
    (hM : Γ ⊢[PRAAx] le one M)
    (orbits : Γ ⊢[PRAAx] requirements S cutoffCoordinate t M a.preimage a.spanRank a.projected a.target
      a.blocks a.interior a.factors a.scale a.moment a.datum)
    (parameters : Γ ⊢[PRAAx] z.guards)
    (fullRank : Γ ⊢[PRAAx] z.full)
    (cap : Γ ⊢[PRAAx] z.determinant)
    (localBounds : Γ ⊢[PRAAx] z.places)
    (finite : Γ ⊢[PRAAx] z.price (target S t M a H gp gm)) :
    Γ ⊢[PRAAx] TerminalOrbitComparison.checks S t M a z.height H gp gm := by
  have h := z.estimates _ parameters.andE₂.andE₂ cap finite
  exact .andI hM (.andI orbits (.andI parameters.andE₁ (.andI parameters.andE₂.andE₁
    (.andI h.andE₁ (.andI parameters.andE₂.andE₂
      (.andI (z.nonzero_of_full fullRank) (.andI localBounds h.andE₂)))))))

#print axioms checks

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOrbitCeiling
