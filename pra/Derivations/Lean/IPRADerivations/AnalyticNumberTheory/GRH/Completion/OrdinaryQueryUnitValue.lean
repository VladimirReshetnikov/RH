import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitFirst
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramSingle

/-! Recover the sole entry of the actual filled reference from the literal
program after both library extensions, reflection and greedy selection. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample frontReader front_at referenceAt originalCoordinates)
open TerminalLatticeSample.OrbitSample (zeroReader oneReader amplitudeReader residueRows)
open TerminalLatticeSample.Pairing (companions)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadRamifiedBudget (accuracy)
open TerminalRateAccount (Exponents)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
variable {Γ : List (Fm PTm 1)}

theorem diagonal {n : ℕ} {Δ : List (Fm PTm n)} (B : PTm n) :
    Δ ⊢[PRAAx] qmul (naturalPoint B) (delta zero zero) ≐ naturalPoint B := by
  have e : Δ ⊢[PRAAx] delta zero zero ≐ qone :=
    Analysis.RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl zero))
  exact (qmul_congr (.eqRefl _) e).eqTrans (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one)))

variable (p : OrbitSample s t) (A C X : PTm 1) (c : ZT 1) (g v : Exponents)

theorem value (degree : Γ ⊢[PRAAx] le one p.a.degree)
    (hb : Γ ⊢[PRAAx] le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t))
    (hr : Γ ⊢[PRAAx] le one (sample p A C X c g v).r) :
    let q := sample p A C X c g v
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    Γ ⊢[PRAAx] cell (referenceAt q.data q.L q.r q.u q.i) zero zero ≐ naturalPoint (accuracy b) := by
  intro q b
  let B := accuracy b
  let K := (sourcePlan p).K
  let w := priced p A C X c g v
  let u : OrbitSample s t := {squarePlan (sourcePlan p) level with
    rates := w.rates, b := w.b, V := w.V, spare := w.spare}
  let E := companions p.a.generator C (packet p).L₀ p.a.degree
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_pos) hb
  have ha : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) pos) pos
  have act := (w.reflected level K A).residue_laws level (Levels.trivial_valid one (le_refl one) (Γ := Γ))
  have key := front_at (Γ := Γ) q.j₀ q.d q.R q.m q.key q.payload
  have h := sizes (Γ := Γ) p A C X c g v
  have hk := le_congr (.eqRefl _) (width (Γ := Γ) p).eqSymm (le_refl one)
  have hR := le_congr (.eqRefl _) h.andE₂.andE₁.eqSymm (le_refl one)
  have hd := le_congr (.eqRefl _) h.andE₂.andE₂.andE₁.eqSymm (le_refl one)
  have raw := SpreadPacketLiteral.at_cell frontReader zeroReader oneReader amplitudeReader residueRows
    q.W q.a.degree q.i q.K q.a.group q.a.support q.inner level.classes q.d B zero zero key
    (u.extended_reads level K A B E degree ha) act.andE₁ hk (le_refl one) (le_refl one) hR hd
  have only : Γ ⊢[PRAAx] q.j₀ ≐ zero := (congrPred (Levels.trivial_order one)).eqTrans (pred_succ zero)
  have entry := occupied (Γ := Γ) p A C X c g v
  have coord := q.first_coordinate entry.andE₁ entry.andE₂ (w.reflected_shape level K A)
    (w.reflected_rows level K A hk (le_refl _)) hR hR hr h.andE₂.andE₂.andE₂ only
  have first := coord.eqTrans (raw.eqTrans (diagonal B))
  have hf := filling (Γ := Γ) p A C X c g v
  exact TerminalReferenceGram.filled_scalar q.data.filling (originalCoordinates q.data q.L q.r q.u q.i)
    q.a.classes q.data.rows q.data.coordinates q.a.columns (naturalPoint B) hf.andE₁ hf.andE₂.andE₁
    (le_congr (.eqRefl _) h.andE₁.eqSymm (le_refl one)) hR hf.andE₂.andE₂ first
    (ofGaussian_canonical _ _ (le_refl one))

#print axioms diagonal
#print axioms value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.UnitPacket
