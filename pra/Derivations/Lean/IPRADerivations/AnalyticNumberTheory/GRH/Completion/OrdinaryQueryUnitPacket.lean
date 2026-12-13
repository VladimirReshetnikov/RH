import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSeedEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonClocked
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionSingleton

/-! Use an occupied empty diagram and a single class of empty tuples.
The computed coordinate size, both packet widths and the number of rows are one.
All input pricing parameters are retained when the final clock is installed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open TerminalContext (Consistent Uses close)
open TerminalRateAccount (Exponents)
open TerminalReferenceGram (blank blank_columns seed_dimensions seed_entry seed_index seed_length)
open TerminalSourceFamilyTable (familyAt tableSize)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalRowSpanGaussianEmbedding (matrix)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}

def level := Levels.trivialCopies (one : PTm 1)

def sourcePlan (p : OrbitSample s t) : OrbitSample s t :=
  {p with S := blank, q := zero, l := zero, i := zero,
          a := {p.a with group := one, support := one}}

variable (p : OrbitSample s t) (A C X : PTm 1) (c : ZT 1) (g v : Exponents)

def packet := literalPlan (sourcePlan p) level

def priced := clocked (packet p) level (sourcePlan p).K A C X c g v

def sample := (priced p A C X c g v).reflectedSample level (sourcePlan p).K A

theorem width : Γ ⊢[PRAAx] (sourcePlan p).K ≐ one :=
  (seed_dimensions blank blank_columns).andE₂

theorem occupied :
    let q := sample p A C X c g v
    Γ ⊢[PRAAx] lt q.l (tableSize q.S) ⋏ le one (length (familyAt q.S q.q q.l)) :=
  .andI (seed_index blank) (le_congr (.eqRefl _) (seed_length blank).eqSymm (le_refl one))

theorem columns :
    Γ ⊢[PRAAx] (sample p A C X c g v).a.columns ≐ one :=
  (congrMul (width p) (Levels.trivial_classes one)).eqTrans (one_mul _)

theorem sizes :
    let q := sample p A C X c g v
    Γ ⊢[PRAAx] q.a.classes ≐ one ⋏ q.R ≐ one ⋏ q.d ≐ one ⋏ q.m ≐ one := by
  intro q
  have w := columns (Γ := Γ) p A C X c g v
  refine .andI (Levels.trivial_classes one) (.andI w (.andI ?_ ?_))
  · exact (congrMul w (pw_zero (succ q.z))).eqTrans (one_mul _)
  · exact (congrMul w (pw_zero q.z)).eqTrans (one_mul _)

theorem filling :
    let d := (sample p A C X c g v).data
    Γ ⊢[PRAAx] d.rows ≐ one ⋏ d.coordinates ≐ one ⋏
      cell (matrix d.filling d.rows d.coordinates) zero zero ≐ qone := by
  intro d
  have e := seed_dimensions (Γ := Γ) blank blank_columns
  exact .andI e.andE₁ (.andI e.andE₂ (seed_entry blank blank_columns))

theorem bounds (max : Maximal Consistent Ω) (degree : le one p.a.degree ∈ Ω)
    (hb : le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t) ∈ Ω) :
    packetBounds (priced p A C X c g v) level (sourcePlan p).K A Ω := by
  have empty : Uses Ω [] := by simp [Uses]
  have valid := close max empty (Levels.trivial_valid one (le_refl one))
  have hk := close max empty (le_congr (.eqRefl _) (width p).eqSymm (le_refl one))
  have pos := close max empty (le_refl one)
  exact clocked_plan (sourcePlan p) level A C X c g v max valid hk pos pos degree hb

#print axioms width
#print axioms occupied
#print axioms columns
#print axioms sizes
#print axioms filling
#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket
