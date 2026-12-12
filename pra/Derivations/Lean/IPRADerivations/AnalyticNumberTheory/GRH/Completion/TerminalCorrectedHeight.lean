import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedPrice

/-! A rational norm can carry the long height directly. The common
degree counts its conjugates. The archimedean input is one bound on
the norm, and the finite inputs use the local gains at that same
degree with the corrections charged separately. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_power)
open GaussianRootSchedule (binaryLength)
open Products (fact)
open RationalGaussianEmbedding (embed)
open RationalPrimeProductHeight (signedBounds)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open TerminalCorrectedPrice (capsAt cost demandAt at_extended)
open TerminalOrbitComparison (Height)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPlaceCeiling (top bottom)
open TerminalPlacePrice (mesh)
open TerminalSignedHeight (support archimedean reading)
open TerminalSourceCredit (count factor lossBound)
open TerminalSourceGain (copiesAt)
open TerminalSourceMeshPrice (value check)

theorem arch {n : ℕ} {Γ : List (Fm PTm n)} (q S U V : PTm n)
    (hv : Γ ⊢[PRAAx] le one V) (h : Γ ⊢[PRAAx] bounded (embed q) U V) :
    Γ ⊢[PRAAx] archimedean q S U V := by
  have raised : Γ ⊢[PRAAx] bounded (embed (power q S)) (pw U S) (pw V S) := by
    ipra_bound_congr (bounded_power _ _ _ S hv h) with [(power_embedding q S).eqSymm]
  exact DeterminantTenRootCap.cleared_bound _ _ _ (pw_one_le hv S) raised

structure Data where
  weights : SourceData
  correction : ZB
  rational : PTm 1
  degree : PTm 1
  scale : PTm 1
  denominator : PTm 1
  exponent : ZT 1
  debit : ZT 1
  extra : PTm 1 := zero

structure Price where
  mesh : PTm 1
  horizon : PTm 1
  divisor : PTm 1
  gain : ZT 1

namespace Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def extent := count a.weights+a.extra
def cutoff := support a.rational a.scale a.extent
def table (r : PTm 1) := capsAt a.weights a.correction r a.scale a.extent a.cutoff
def upper := top a.denominator a.degree a.exponent
def lower := bottom a.denominator a.degree a.exponent

def height (r : PTm 1) : Height :=
  ⟨a.rational,a.table r,a.extent,a.scale,a.degree,a.upper,a.lower,a.denominator,
    binaryLength (mesh (a.table r) a.cutoff a.degree a.denominator)⟩

def guards := le one a.degree ⋏ le one a.scale ⋏ le one a.denominator

def sizes (r : PTm 1) :=
  nonzero a.rational ⋏ bounded (embed a.rational) a.upper a.lower ⋏
    TerminalCorrectedGain.tests (copiesAt a.weights r) a.correction a.scale
      a.rational a.scale a.degree a.extent a.cutoff (var 0)

def source :=
  let s := a.weights
  le one s.baseLogDen ⋏ le one s.conductor ⋏ le one s.near ⋏ le s.near s.far ⋏
    le one s.base ⋏ dvd (s.conductor*s.far) s.base ⋏ le s.far s.exceptionPrime

def payments (r : PTm 1) (b : ZT 1) (p : Price) :=
  let s := a.weights
  let M := p.mesh
  let L := p.horizon
  le one M ⋏ le (M*a.extent) L ⋏ le (demandAt s a.correction r a.scale a.denominator a.extent) M ⋏
    le one p.divisor ⋏
    le (factor s*ap2 (sumF (s.lossCost M (fact L))) (count s) (var 0)) (lossBound s (fact L)) ⋏
    zle p.gain (ZT.ofNat p.divisor*ZT.ofNat (value s M L)) ⋏
    check s r a.denominator one p.divisor M L (a.exponent+a.debit) b p.gain ⋏
    cost a.correction a.extent a.scale a.denominator M L a.debit

def checks (r : PTm 1) (b : ZT 1) (p : Price) :=
  a.guards ⋏ a.sizes r ⋏ a.source ⋏ a.payments r b p

theorem estimates (r : PTm 1) (b : ZT 1) (p : Price)
    (h : Γ ⊢[PRAAx] a.checks r b p) :
    let z := a.height r
    Γ ⊢[PRAAx] le one z.degree ⋏ le one z.power ⋏ le one z.upperDen ⋏ le one z.denominator ⋏
      nonzero z.rational ⋏ signedBounds z.caps a.cutoff z.rational z.power z.degree ⋏
      archimedean z.rational z.power z.upperNum z.upperDen ⋏
      reading z.caps a.cutoff z.power z.degree z.upperNum z.upperDen z.denominator z.precision b := by
  intro z
  dsimp only [checks,guards,sizes,source,payments] at h
  ipra_rcases h as ⟨⟨hm,hs,hD⟩,⟨nz,bound,places⟩,⟨hF,hQ,hx,hN,hb,div,hp⟩,
    hM,hL,funded,hJ,loss,gain,pay,finite⟩
  have hc : Γ ⊢[PRAAx] le a.extent a.cutoff := le_add_left _ _
  have balance := at_extended a.weights a.correction r a.extent a.cutoff a.scale a.degree a.denominator
    p.divisor p.mesh p.horizon a.exponent a.debit b p.gain hs hm hD (le_add_right _ _) hc hM hL funded
    hF hQ hx hN hb div hp hJ loss gain pay finite
  have read := TerminalPlaceCeiling.fixed (a.table r) a.cutoff a.scale a.degree a.denominator
    a.exponent b hD balance
  have signed := TerminalCorrectedGain.signed (copiesAt a.weights r) a.correction a.scale
    a.rational a.scale a.degree a.extent a.cutoff (var 0) hc places
  exact .andI hm (.andI hs (.andI read.andE₁ (.andI hD (.andI nz (.andI signed
    (.andI (arch _ _ _ _ read.andE₁ bound) read.andE₂))))))

#print axioms estimates

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedHeight
