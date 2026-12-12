import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPrimeDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantDescent

/-! Replace the square-denominator test on every marked inverse
by the dimension-dependent denominator p^N. The trace isometry
and inverse identity used to sharpen it come from the raw split. -/

set_option autoImplicit false
set_option maxHeartbeats 275000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open SourceCoefficientReductionSignedScalar (signed signed_mul signed_congr)
open SpreadNeighborAtlas (owner live)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices chart)
open SpreadNeighborLattice (preserves)
open SpreadNeighborIntegral (integral integer)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborDiscriminantDual (dual)
open SpreadNeighborClearing (clear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clear_power (x p N : PTm n)
    (v : Γ ⊢[PRAAx] integer (clear x (pw p N))) :
    Γ ⊢[PRAAx] integer (clear x (pw p (succ N))) := by
  have e : Γ ⊢[PRAAx] qmul (signed (pw p N) zero) (signed p zero) ≐ signed (pw p (succ N)) zero := by
    refine (signed_mul _ _ _ _).eqTrans (signed_congr ?_)
    ipra_rw [pw_succ]
    ipra_ring
  exact SpreadNeighborCoprimeClearing.replace
    ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) e))
    (SpreadNeighborIntegralProduct.multiply v (SpreadNeighborDiscriminantScalar.integer_signed _ _))

theorem raise_power {G N p : PTm n}
    (v : Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N (pw p N)) :
    Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N (pw p (succ N)) := by
  ipra_enter [hi,hj] with [v] using [SpreadNeighborRowTests.subst_scaled,
    GaussianPolynomialDeterminantTerms.subst_cell,SpreadNeighborIntegral.subst_integer,
    SpreadNeighborClearing.subst_clear]
  exact clear_power _ _ _ (SpreadNeighborRowTests.entry v hi hj)

def coarseTests (T : Tables) (W : Matrices) (S A : PTm 2) (Δ p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (owner d) y
  let X := inst2 W.map d y
  let G := inst2 W.inverse d y
  let s := inst2 S (owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    SpreadNeighborRowTests.scaled G N (pw p N) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    dual (inst2 A (owner d) y) s Δ N

theorem sharpen_chart (T : Tables) (W : Matrices) (S A : PTm 2) (Δ p i f N d y L : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (good : Γ ⊢[PRAAx] neg (rem Δ p ≐ zero))
    (hl : Γ ⊢[PRAAx] lt zero L) (c : Γ ⊢[PRAAx] chart W T.atlas N d y)
    (r : Γ ⊢[PRAAx] preserves T.forms L N (pairT zero (pairT (owner d) y))
      (pairT one (pairT (inst2 T.complement d y) y)) (inst2 W.map d y))
    (v : Γ ⊢[PRAAx] coarseTests T W S A Δ p i f N d y) :
    Γ ⊢[PRAAx] traceTests T W S A Δ p i f N d y := by
  ipra_obtain ⟨hx,cols,g,s,u,a⟩ := v
  refine .andI hx (.andI cols (.andI ?_ (.andI s (.andI u a))))
  refine SpreadNeighborPrimeDenominator.at_prime hp good u hx
    (SpreadNeighborRepresentative.chart_inverse c).andE₂ ?_ s a (raise_power g)
  ipra_elim r at zero with [hl] using [SpreadMatrixTrace.subst_same,SpreadNeighborTraceForm.subst_pull]

theorem marked_coarse (A : Program) (seed split places Δ : PTm 1)
    (F G S R : PTm 2) (E : PTm 1) (i x s d : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x)))
    (good : Γ ⊢[PRAAx] neg (rem (inst1 Δ x) (inst1 split (pairT i x)) ≐ zero)) :
    let C := traceData A.base.size split Δ S R
    let J := A.sourceProgram seed split places F G C
    let B := J.sized seed
    let T := (J.descend seed).install.finalTables
    let W := B.chosenMaps F G E
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let z := pairT i x
    let N := inst1 J.base.size y
    let L := inst1 J.params.forms y
    let f := inst1 places x
    (Γ ⊢[PRAAx] B.frames x) →
    (Γ ⊢[PRAAx] lt (succ i) (inst1 J.height x)) →
    (Γ ⊢[PRAAx] live T.atlas d y) →
    (Γ ⊢[PRAAx] lt zero L) →
    (Γ ⊢[PRAAx] inst1 J.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le (inst1 J.base.size z) N) →
    (Γ ⊢[PRAAx] B.rawSplit T.matrices F G E s d z y) →
    (Γ ⊢[PRAAx] coarseTests T W S R (inst1 Δ x) p i f N d y) →
    (Γ ⊢[PRAAx] traceTests T W S R (inst1 Δ x) p i f N d y) := by
  intro C J B T W p y z N L f h ht hl m a dim raw tests
  let Z := A.withSource seed split places F G C
  have q := marked_at (A := J) (seed := seed) (a := f) (s := s) T.matrices F G E h ht hl hp
    (places_degree split places i x)
    (labeled_at ((Z.withReaders split).chartsFor split) seed split places d i x) a dim raw
  exact sharpen_chart T W S R _ _ _ _ _ _ _ _ hp good m q.andE₁ q.andE₂ tests

#print axioms marked_coarse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
